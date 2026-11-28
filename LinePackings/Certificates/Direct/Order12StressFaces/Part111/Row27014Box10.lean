module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27014_10_start : Option (Grid 12) := box27014_10_startRows.map Grid.ofRows
private theorem box27014_10_start_eq : (some (angleStart row27014Pattern row27014Cuts (207482242207841, 207851678114774))) = box27014_10_start := by decide +kernel

private def box27014_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_start.bind (run row27014Orientation.signs 13 0x215092b7b28787b2502132802150b28761528052605285315021))).map Grid.toRows)
private def box27014_10_gram0_run0 : Option (Grid 12) := box27014_10_gram0_run0Rows.map Grid.ofRows
private theorem box27014_10_gram0_run0_eq : (box27014_10_start.bind (run row27014Orientation.signs 13 0x215092b7b28787b2502132802150b28761528052605285315021)) = box27014_10_gram0_run0 := by decide +kernel

private theorem box27014_10_gram0_run : box27014_10_start.bind (run row27014Orientation.signs 13 0x215092b7b28787b2502132802150b28761528052605285315021) = box27014_10_gram0_run0 :=
  box27014_10_gram0_run0_eq

private def box27014_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram0_run0 0 0 4 6 (-116128698489512) false).map Grid.toRows)
private def box27014_10_gram0_left : Option (Grid 12) := box27014_10_gram0_leftRows.map Grid.ofRows
private theorem box27014_10_gram0_left_eq : splitChild? row27014Orientation.signs box27014_10_gram0_run0 0 0 4 6 (-116128698489512) false = box27014_10_gram0_left := by decide +kernel

private def box27014_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram0_run0 0 0 4 6 (-116128698489512) true).map Grid.toRows)
private def box27014_10_gram0_right : Option (Grid 12) := box27014_10_gram0_rightRows.map Grid.ofRows
private theorem box27014_10_gram0_right_eq : splitChild? row27014Orientation.signs box27014_10_gram0_run0 0 0 4 6 (-116128698489512) true = box27014_10_gram0_right := by decide +kernel

private theorem box27014_10_gram1_run : box27014_10_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram0_left

private def box27014_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram0_left 0 0 0 6 (117104441560220) false).map Grid.toRows)
private def box27014_10_gram1_left : Option (Grid 12) := box27014_10_gram1_leftRows.map Grid.ofRows
private theorem box27014_10_gram1_left_eq : splitChild? row27014Orientation.signs box27014_10_gram0_left 0 0 0 6 (117104441560220) false = box27014_10_gram1_left := by decide +kernel

private def box27014_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram0_left 0 0 0 6 (117104441560220) true).map Grid.toRows)
private def box27014_10_gram1_right : Option (Grid 12) := box27014_10_gram1_rightRows.map Grid.ofRows
private theorem box27014_10_gram1_right_eq : splitChild? row27014Orientation.signs box27014_10_gram0_left 0 0 0 6 (117104441560220) true = box27014_10_gram1_right := by decide +kernel

private theorem box27014_10_gram2_run : box27014_10_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram1_left

private def box27014_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram1_left 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27014_10_gram2_left : Option (Grid 12) := box27014_10_gram2_leftRows.map Grid.ofRows
private theorem box27014_10_gram2_left_eq : splitChild? row27014Orientation.signs box27014_10_gram1_left 0 0 4 6 (-161990188302143) false = box27014_10_gram2_left := by decide +kernel

private def box27014_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram1_left 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27014_10_gram2_right : Option (Grid 12) := box27014_10_gram2_rightRows.map Grid.ofRows
private theorem box27014_10_gram2_right_eq : splitChild? row27014Orientation.signs box27014_10_gram1_left 0 0 4 6 (-161990188302143) true = box27014_10_gram2_right := by decide +kernel

private def box27014_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram2_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_10_gram3_run0 : Option (Grid 12) := box27014_10_gram3_run0Rows.map Grid.ofRows
private theorem box27014_10_gram3_run0_eq : (box27014_10_gram2_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_10_gram3_run0 := by decide +kernel

private theorem box27014_10_gram3_run : box27014_10_gram2_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_10_gram3_run0 :=
  box27014_10_gram3_run0_eq

private def box27014_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram3_run0 0 0 0 6 (74336069449233) false).map Grid.toRows)
private def box27014_10_gram3_left : Option (Grid 12) := box27014_10_gram3_leftRows.map Grid.ofRows
private theorem box27014_10_gram3_left_eq : splitChild? row27014Orientation.signs box27014_10_gram3_run0 0 0 0 6 (74336069449233) false = box27014_10_gram3_left := by decide +kernel

private def box27014_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram3_run0 0 0 0 6 (74336069449233) true).map Grid.toRows)
private def box27014_10_gram3_right : Option (Grid 12) := box27014_10_gram3_rightRows.map Grid.ofRows
private theorem box27014_10_gram3_right_eq : splitChild? row27014Orientation.signs box27014_10_gram3_run0 0 0 0 6 (74336069449233) true = box27014_10_gram3_right := by decide +kernel

private def box27014_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140))).map Grid.toRows)
private def box27014_10_gram4_run0 : Option (Grid 12) := box27014_10_gram4_run0Rows.map Grid.ofRows
private theorem box27014_10_gram4_run0_eq : (box27014_10_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140)) = box27014_10_gram4_run0 := by decide +kernel

private theorem box27014_10_gram4_run : box27014_10_gram3_left.bind (run row27014Orientation.signs 3 0x631090626140) = box27014_10_gram4_run0 :=
  box27014_10_gram4_run0_eq

private def box27014_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram4_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27014_10_gram4_left : Option (Grid 12) := box27014_10_gram4_leftRows.map Grid.ofRows
private theorem box27014_10_gram4_left_eq : splitChild? row27014Orientation.signs box27014_10_gram4_run0 0 0 4 6 (-184920933208459) false = box27014_10_gram4_left := by decide +kernel

private def box27014_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram4_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27014_10_gram4_right : Option (Grid 12) := box27014_10_gram4_rightRows.map Grid.ofRows
private theorem box27014_10_gram4_right_eq : splitChild? row27014Orientation.signs box27014_10_gram4_run0 0 0 4 6 (-184920933208459) true = box27014_10_gram4_right := by decide +kernel

private def box27014_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_10_gram5_run0 : Option (Grid 12) := box27014_10_gram5_run0Rows.map Grid.ofRows
private theorem box27014_10_gram5_run0_eq : (box27014_10_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_10_gram5_run0 := by decide +kernel

private theorem box27014_10_gram5_run : box27014_10_gram4_left.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_10_gram5_run0 :=
  box27014_10_gram5_run0_eq

def box27014_10_gram5 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_10_gram5_checked : box27014_10_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram5_run (by decide +kernel)

private def box27014_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340))).map Grid.toRows)
private def box27014_10_gram6_run0 : Option (Grid 12) := box27014_10_gram6_run0Rows.map Grid.ofRows
private theorem box27014_10_gram6_run0_eq : (box27014_10_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340)) = box27014_10_gram6_run0 := by decide +kernel

private theorem box27014_10_gram6_run : box27014_10_gram4_right.bind (run row27014Orientation.signs 5 0x60949064904393646340) = box27014_10_gram6_run0 :=
  box27014_10_gram6_run0_eq

def box27014_10_gram6 : Tree 12 := .close 5 0x60949064904393646340
private theorem box27014_10_gram6_checked : box27014_10_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram6_run (by decide +kernel)

def box27014_10_gram4 : Tree 12 := .split 3 0x631090626140 4 6 (-184920933208459) box27014_10_gram5 box27014_10_gram6
private theorem box27014_10_gram4_checked : box27014_10_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram4_run box27014_10_gram4_left_eq box27014_10_gram4_right_eq box27014_10_gram5_checked box27014_10_gram6_checked

private theorem box27014_10_gram7_run : box27014_10_gram3_right.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram3_right :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram3_right

private def box27014_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram3_right 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27014_10_gram7_left : Option (Grid 12) := box27014_10_gram7_leftRows.map Grid.ofRows
private theorem box27014_10_gram7_left_eq : splitChild? row27014Orientation.signs box27014_10_gram3_right 0 0 4 6 (-184920933208459) false = box27014_10_gram7_left := by decide +kernel

private def box27014_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram3_right 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27014_10_gram7_right : Option (Grid 12) := box27014_10_gram7_rightRows.map Grid.ofRows
private theorem box27014_10_gram7_right_eq : splitChild? row27014Orientation.signs box27014_10_gram3_right 0 0 4 6 (-184920933208459) true = box27014_10_gram7_right := by decide +kernel

private def box27014_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram7_left.bind (run row27014Orientation.signs 32 0x8042804184904280986098408240843084204296609480439062804292819031849021606140913060949062804290314296925391439043328042659864936480435410849663946340))).map Grid.toRows)
private def box27014_10_gram8_run0 : Option (Grid 12) := box27014_10_gram8_run0Rows.map Grid.ofRows
private theorem box27014_10_gram8_run0_eq : (box27014_10_gram7_left.bind (run row27014Orientation.signs 32 0x8042804184904280986098408240843084204296609480439062804292819031849021606140913060949062804290314296925391439043328042659864936480435410849663946340)) = box27014_10_gram8_run0 := by decide +kernel

private def box27014_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram8_run0.bind (run row27014Orientation.signs 5 0x80428041849042809860))).map Grid.toRows)
private def box27014_10_gram8_run32 : Option (Grid 12) := box27014_10_gram8_run32Rows.map Grid.ofRows
private theorem box27014_10_gram8_run32_eq : (box27014_10_gram8_run0.bind (run row27014Orientation.signs 5 0x80428041849042809860)) = box27014_10_gram8_run32 := by decide +kernel

private theorem box27014_10_gram8_run : box27014_10_gram7_left.bind (run row27014Orientation.signs 37 0x8042804184904280986098408240843084204296609480439062804292819031849021606140913060949062804290314296925391439043328042659864936480435410849663946340) = box27014_10_gram8_run32 :=
  run_from_eq row27014Orientation.signs 32 5 0x8042804184904280986098408240843084204296609480439062804292819031849021606140913060949062804290314296925391439043328042659864936480435410849663946340 box27014_10_gram8_run0_eq (box27014_10_gram8_run32_eq)

def box27014_10_gram8 : Tree 12 := .close 37 0x8042804184904280986098408240843084204296609480439062804292819031849021606140913060949062804290314296925391439043328042659864936480435410849663946340
private theorem box27014_10_gram8_checked : box27014_10_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram8_run (by decide +kernel)

private def box27014_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram7_right.bind (run row27014Orientation.signs 8 0x90649062903192539143904393646340))).map Grid.toRows)
private def box27014_10_gram9_run0 : Option (Grid 12) := box27014_10_gram9_run0Rows.map Grid.ofRows
private theorem box27014_10_gram9_run0_eq : (box27014_10_gram7_right.bind (run row27014Orientation.signs 8 0x90649062903192539143904393646340)) = box27014_10_gram9_run0 := by decide +kernel

private theorem box27014_10_gram9_run : box27014_10_gram7_right.bind (run row27014Orientation.signs 8 0x90649062903192539143904393646340) = box27014_10_gram9_run0 :=
  box27014_10_gram9_run0_eq

def box27014_10_gram9 : Tree 12 := .close 8 0x90649062903192539143904393646340
private theorem box27014_10_gram9_checked : box27014_10_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram9_run (by decide +kernel)

def box27014_10_gram7 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27014_10_gram8 box27014_10_gram9
private theorem box27014_10_gram7_checked : box27014_10_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram7_run box27014_10_gram7_left_eq box27014_10_gram7_right_eq box27014_10_gram8_checked box27014_10_gram9_checked

def box27014_10_gram3 : Tree 12 := .split 1 0x6394 0 6 (74336069449233) box27014_10_gram4 box27014_10_gram7
private theorem box27014_10_gram3_checked : box27014_10_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram3_run box27014_10_gram3_left_eq box27014_10_gram3_right_eq box27014_10_gram4_checked box27014_10_gram7_checked

private theorem box27014_10_gram10_run : box27014_10_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram2_right

private def box27014_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram2_right 0 0 0 6 (74336069449233) false).map Grid.toRows)
private def box27014_10_gram10_left : Option (Grid 12) := box27014_10_gram10_leftRows.map Grid.ofRows
private theorem box27014_10_gram10_left_eq : splitChild? row27014Orientation.signs box27014_10_gram2_right 0 0 0 6 (74336069449233) false = box27014_10_gram10_left := by decide +kernel

private def box27014_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram2_right 0 0 0 6 (74336069449233) true).map Grid.toRows)
private def box27014_10_gram10_right : Option (Grid 12) := box27014_10_gram10_rightRows.map Grid.ofRows
private theorem box27014_10_gram10_right_eq : splitChild? row27014Orientation.signs box27014_10_gram2_right 0 0 0 6 (74336069449233) true = box27014_10_gram10_right := by decide +kernel

private def box27014_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram10_left.bind (run row27014Orientation.signs 12 0x42964231546032502150652092b7b2875062876142606140))).map Grid.toRows)
private def box27014_10_gram11_run0 : Option (Grid 12) := box27014_10_gram11_run0Rows.map Grid.ofRows
private theorem box27014_10_gram11_run0_eq : (box27014_10_gram10_left.bind (run row27014Orientation.signs 12 0x42964231546032502150652092b7b2875062876142606140)) = box27014_10_gram11_run0 := by decide +kernel

private theorem box27014_10_gram11_run : box27014_10_gram10_left.bind (run row27014Orientation.signs 12 0x42964231546032502150652092b7b2875062876142606140) = box27014_10_gram11_run0 :=
  box27014_10_gram11_run0_eq

private def box27014_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram11_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27014_10_gram11_left : Option (Grid 12) := box27014_10_gram11_leftRows.map Grid.ofRows
private theorem box27014_10_gram11_left_eq : splitChild? row27014Orientation.signs box27014_10_gram11_run0 0 0 4 6 (-139059443395828) false = box27014_10_gram11_left := by decide +kernel

private def box27014_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram11_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27014_10_gram11_right : Option (Grid 12) := box27014_10_gram11_rightRows.map Grid.ofRows
private theorem box27014_10_gram11_right_eq : splitChild? row27014Orientation.signs box27014_10_gram11_run0 0 0 4 6 (-139059443395828) true = box27014_10_gram11_right := by decide +kernel

private def box27014_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram11_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042423132405420429693646340))).map Grid.toRows)
private def box27014_10_gram12_run0 : Option (Grid 12) := box27014_10_gram12_run0Rows.map Grid.ofRows
private theorem box27014_10_gram12_run0_eq : (box27014_10_gram11_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042423132405420429693646340)) = box27014_10_gram12_run0 := by decide +kernel

private theorem box27014_10_gram12_run : box27014_10_gram11_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042423132405420429693646340) = box27014_10_gram12_run0 :=
  box27014_10_gram12_run0_eq

def box27014_10_gram12 : Tree 12 := .close 12 0x609490649053904390625042423132405420429693646340
private theorem box27014_10_gram12_checked : box27014_10_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram12_run (by decide +kernel)

private def box27014_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram11_right.bind (run row27014Orientation.signs 11 0x50425041425054204296504250414231546021606140))).map Grid.toRows)
private def box27014_10_gram13_run0 : Option (Grid 12) := box27014_10_gram13_run0Rows.map Grid.ofRows
private theorem box27014_10_gram13_run0_eq : (box27014_10_gram11_right.bind (run row27014Orientation.signs 11 0x50425041425054204296504250414231546021606140)) = box27014_10_gram13_run0 := by decide +kernel

private theorem box27014_10_gram13_run : box27014_10_gram11_right.bind (run row27014Orientation.signs 11 0x50425041425054204296504250414231546021606140) = box27014_10_gram13_run0 :=
  box27014_10_gram13_run0_eq

def box27014_10_gram13 : Tree 12 := .close 11 0x50425041425054204296504250414231546021606140
private theorem box27014_10_gram13_checked : box27014_10_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram13_run (by decide +kernel)

def box27014_10_gram11 : Tree 12 := .split 12 0x42964231546032502150652092b7b2875062876142606140 4 6 (-139059443395828) box27014_10_gram12 box27014_10_gram13
private theorem box27014_10_gram11_checked : box27014_10_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram11_run box27014_10_gram11_left_eq box27014_10_gram11_right_eq box27014_10_gram12_checked box27014_10_gram13_checked

private def box27014_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340))).map Grid.toRows)
private def box27014_10_gram14_run0 : Option (Grid 12) := box27014_10_gram14_run0Rows.map Grid.ofRows
private theorem box27014_10_gram14_run0_eq : (box27014_10_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340)) = box27014_10_gram14_run0 := by decide +kernel

private theorem box27014_10_gram14_run : box27014_10_gram10_right.bind (run row27014Orientation.signs 5 0x91439043936490626340) = box27014_10_gram14_run0 :=
  box27014_10_gram14_run0_eq

private def box27014_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram14_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27014_10_gram14_left : Option (Grid 12) := box27014_10_gram14_leftRows.map Grid.ofRows
private theorem box27014_10_gram14_left_eq : splitChild? row27014Orientation.signs box27014_10_gram14_run0 0 0 4 6 (-139059443395828) false = box27014_10_gram14_left := by decide +kernel

private def box27014_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram14_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27014_10_gram14_right : Option (Grid 12) := box27014_10_gram14_rightRows.map Grid.ofRows
private theorem box27014_10_gram14_right_eq : splitChild? row27014Orientation.signs box27014_10_gram14_run0 0 0 4 6 (-139059443395828) true = box27014_10_gram14_right := by decide +kernel

private def box27014_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_10_gram15_run0 : Option (Grid 12) := box27014_10_gram15_run0Rows.map Grid.ofRows
private theorem box27014_10_gram15_run0_eq : (box27014_10_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_10_gram15_run0 := by decide +kernel

private theorem box27014_10_gram15_run : box27014_10_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_10_gram15_run0 :=
  box27014_10_gram15_run0_eq

def box27014_10_gram15 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_10_gram15_checked : box27014_10_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram15_run (by decide +kernel)

private def box27014_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_10_gram16_run0 : Option (Grid 12) := box27014_10_gram16_run0Rows.map Grid.ofRows
private theorem box27014_10_gram16_run0_eq : (box27014_10_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_10_gram16_run0 := by decide +kernel

private theorem box27014_10_gram16_run : box27014_10_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_10_gram16_run0 :=
  box27014_10_gram16_run0_eq

def box27014_10_gram16 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_10_gram16_checked : box27014_10_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram16_run (by decide +kernel)

def box27014_10_gram14 : Tree 12 := .split 5 0x91439043936490626340 4 6 (-139059443395828) box27014_10_gram15 box27014_10_gram16
private theorem box27014_10_gram14_checked : box27014_10_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram14_run box27014_10_gram14_left_eq box27014_10_gram14_right_eq box27014_10_gram15_checked box27014_10_gram16_checked

def box27014_10_gram10 : Tree 12 := .split 0 0x0 0 6 (74336069449233) box27014_10_gram11 box27014_10_gram14
private theorem box27014_10_gram10_checked : box27014_10_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram10_run box27014_10_gram10_left_eq box27014_10_gram10_right_eq box27014_10_gram11_checked box27014_10_gram14_checked

def box27014_10_gram2 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27014_10_gram3 box27014_10_gram10
private theorem box27014_10_gram2_checked : box27014_10_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram2_run box27014_10_gram2_left_eq box27014_10_gram2_right_eq box27014_10_gram3_checked box27014_10_gram10_checked

private theorem box27014_10_gram17_run : box27014_10_gram1_right.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram1_right :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram1_right

private def box27014_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram1_right 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27014_10_gram17_left : Option (Grid 12) := box27014_10_gram17_leftRows.map Grid.ofRows
private theorem box27014_10_gram17_left_eq : splitChild? row27014Orientation.signs box27014_10_gram1_right 0 0 4 6 (-161990188302143) false = box27014_10_gram17_left := by decide +kernel

private def box27014_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram1_right 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27014_10_gram17_right : Option (Grid 12) := box27014_10_gram17_rightRows.map Grid.ofRows
private theorem box27014_10_gram17_right_eq : splitChild? row27014Orientation.signs box27014_10_gram1_right 0 0 4 6 (-161990188302143) true = box27014_10_gram17_right := by decide +kernel

private def box27014_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram17_left.bind (run row27014Orientation.signs 6 0x423132802180429680438460))).map Grid.toRows)
private def box27014_10_gram18_run0 : Option (Grid 12) := box27014_10_gram18_run0Rows.map Grid.ofRows
private theorem box27014_10_gram18_run0_eq : (box27014_10_gram17_left.bind (run row27014Orientation.signs 6 0x423132802180429680438460)) = box27014_10_gram18_run0 := by decide +kernel

private theorem box27014_10_gram18_run : box27014_10_gram17_left.bind (run row27014Orientation.signs 6 0x423132802180429680438460) = box27014_10_gram18_run0 :=
  box27014_10_gram18_run0_eq

private def box27014_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram18_run0 0 0 0 6 (159872813671207) false).map Grid.toRows)
private def box27014_10_gram18_left : Option (Grid 12) := box27014_10_gram18_leftRows.map Grid.ofRows
private theorem box27014_10_gram18_left_eq : splitChild? row27014Orientation.signs box27014_10_gram18_run0 0 0 0 6 (159872813671207) false = box27014_10_gram18_left := by decide +kernel

private def box27014_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram18_run0 0 0 0 6 (159872813671207) true).map Grid.toRows)
private def box27014_10_gram18_right : Option (Grid 12) := box27014_10_gram18_rightRows.map Grid.ofRows
private theorem box27014_10_gram18_right_eq : splitChild? row27014Orientation.signs box27014_10_gram18_run0 0 0 0 6 (159872813671207) true = box27014_10_gram18_right := by decide +kernel

private def box27014_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram18_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_10_gram19_run0 : Option (Grid 12) := box27014_10_gram19_run0Rows.map Grid.ofRows
private theorem box27014_10_gram19_run0_eq : (box27014_10_gram18_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_10_gram19_run0 := by decide +kernel

private theorem box27014_10_gram19_run : box27014_10_gram18_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_10_gram19_run0 :=
  box27014_10_gram19_run0_eq

private def box27014_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram19_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27014_10_gram19_left : Option (Grid 12) := box27014_10_gram19_leftRows.map Grid.ofRows
private theorem box27014_10_gram19_left_eq : splitChild? row27014Orientation.signs box27014_10_gram19_run0 0 0 4 6 (-184920933208459) false = box27014_10_gram19_left := by decide +kernel

private def box27014_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram19_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27014_10_gram19_right : Option (Grid 12) := box27014_10_gram19_rightRows.map Grid.ofRows
private theorem box27014_10_gram19_right_eq : splitChild? row27014Orientation.signs box27014_10_gram19_run0 0 0 4 6 (-184920933208459) true = box27014_10_gram19_right := by decide +kernel

private def box27014_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram19_left.bind (run row27014Orientation.signs 8 0x82404296928042809086986480438460))).map Grid.toRows)
private def box27014_10_gram20_run0 : Option (Grid 12) := box27014_10_gram20_run0Rows.map Grid.ofRows
private theorem box27014_10_gram20_run0_eq : (box27014_10_gram19_left.bind (run row27014Orientation.signs 8 0x82404296928042809086986480438460)) = box27014_10_gram20_run0 := by decide +kernel

private theorem box27014_10_gram20_run : box27014_10_gram19_left.bind (run row27014Orientation.signs 8 0x82404296928042809086986480438460) = box27014_10_gram20_run0 :=
  box27014_10_gram20_run0_eq

def box27014_10_gram20 : Tree 12 := .close 8 0x82404296928042809086986480438460
private theorem box27014_10_gram20_checked : box27014_10_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram20_run (by decide +kernel)

private def box27014_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram19_right.bind (run row27014Orientation.signs 14 0x82408430842042969253804242808420429680969086986493646340))).map Grid.toRows)
private def box27014_10_gram21_run0 : Option (Grid 12) := box27014_10_gram21_run0Rows.map Grid.ofRows
private theorem box27014_10_gram21_run0_eq : (box27014_10_gram19_right.bind (run row27014Orientation.signs 14 0x82408430842042969253804242808420429680969086986493646340)) = box27014_10_gram21_run0 := by decide +kernel

private theorem box27014_10_gram21_run : box27014_10_gram19_right.bind (run row27014Orientation.signs 14 0x82408430842042969253804242808420429680969086986493646340) = box27014_10_gram21_run0 :=
  box27014_10_gram21_run0_eq

def box27014_10_gram21 : Tree 12 := .close 14 0x82408430842042969253804242808420429680969086986493646340
private theorem box27014_10_gram21_checked : box27014_10_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram21_run (by decide +kernel)

def box27014_10_gram19 : Tree 12 := .split 1 0x9062 4 6 (-184920933208459) box27014_10_gram20 box27014_10_gram21
private theorem box27014_10_gram19_checked : box27014_10_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram19_run box27014_10_gram19_left_eq box27014_10_gram19_right_eq box27014_10_gram20_checked box27014_10_gram21_checked

private def box27014_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram18_right.bind (run row27014Orientation.signs 1 0x8460))).map Grid.toRows)
private def box27014_10_gram22_run0 : Option (Grid 12) := box27014_10_gram22_run0Rows.map Grid.ofRows
private theorem box27014_10_gram22_run0_eq : (box27014_10_gram18_right.bind (run row27014Orientation.signs 1 0x8460)) = box27014_10_gram22_run0 := by decide +kernel

private theorem box27014_10_gram22_run : box27014_10_gram18_right.bind (run row27014Orientation.signs 1 0x8460) = box27014_10_gram22_run0 :=
  box27014_10_gram22_run0_eq

def box27014_10_gram22 : Tree 12 := .close 1 0x8460
private theorem box27014_10_gram22_checked : box27014_10_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram22_run (by decide +kernel)

def box27014_10_gram18 : Tree 12 := .split 6 0x423132802180429680438460 0 6 (159872813671207) box27014_10_gram19 box27014_10_gram22
private theorem box27014_10_gram18_checked : box27014_10_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram18_run box27014_10_gram18_left_eq box27014_10_gram18_right_eq box27014_10_gram19_checked box27014_10_gram22_checked

private def box27014_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram17_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_10_gram23_run0 : Option (Grid 12) := box27014_10_gram23_run0Rows.map Grid.ofRows
private theorem box27014_10_gram23_run0_eq : (box27014_10_gram17_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_10_gram23_run0 := by decide +kernel

private theorem box27014_10_gram23_run : box27014_10_gram17_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_10_gram23_run0 :=
  box27014_10_gram23_run0_eq

private def box27014_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram23_run0 0 0 0 6 (159872813671207) false).map Grid.toRows)
private def box27014_10_gram23_left : Option (Grid 12) := box27014_10_gram23_leftRows.map Grid.ofRows
private theorem box27014_10_gram23_left_eq : splitChild? row27014Orientation.signs box27014_10_gram23_run0 0 0 0 6 (159872813671207) false = box27014_10_gram23_left := by decide +kernel

private def box27014_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram23_run0 0 0 0 6 (159872813671207) true).map Grid.toRows)
private def box27014_10_gram23_right : Option (Grid 12) := box27014_10_gram23_rightRows.map Grid.ofRows
private theorem box27014_10_gram23_right_eq : splitChild? row27014Orientation.signs box27014_10_gram23_run0 0 0 0 6 (159872813671207) true = box27014_10_gram23_right := by decide +kernel

private def box27014_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram23_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_10_gram24_run0 : Option (Grid 12) := box27014_10_gram24_run0Rows.map Grid.ofRows
private theorem box27014_10_gram24_run0_eq : (box27014_10_gram23_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_10_gram24_run0 := by decide +kernel

private theorem box27014_10_gram24_run : box27014_10_gram23_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_10_gram24_run0 :=
  box27014_10_gram24_run0_eq

private def box27014_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram24_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27014_10_gram24_left : Option (Grid 12) := box27014_10_gram24_leftRows.map Grid.ofRows
private theorem box27014_10_gram24_left_eq : splitChild? row27014Orientation.signs box27014_10_gram24_run0 0 0 4 6 (-139059443395828) false = box27014_10_gram24_left := by decide +kernel

private def box27014_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram24_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27014_10_gram24_right : Option (Grid 12) := box27014_10_gram24_rightRows.map Grid.ofRows
private theorem box27014_10_gram24_right_eq : splitChild? row27014Orientation.signs box27014_10_gram24_run0 0 0 4 6 (-139059443395828) true = box27014_10_gram24_right := by decide +kernel

private def box27014_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram24_left.bind (run row27014Orientation.signs 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140))).map Grid.toRows)
private def box27014_10_gram25_run0 : Option (Grid 12) := box27014_10_gram25_run0Rows.map Grid.ofRows
private theorem box27014_10_gram25_run0_eq : (box27014_10_gram24_left.bind (run row27014Orientation.signs 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140)) = box27014_10_gram25_run0 := by decide +kernel

private theorem box27014_10_gram25_run : box27014_10_gram24_left.bind (run row27014Orientation.signs 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140) = box27014_10_gram25_run0 :=
  box27014_10_gram25_run0_eq

def box27014_10_gram25 : Tree 12 := .close 20 0x40323241423132402140429692534231328021608096426598649364846361436542426063406140
private theorem box27014_10_gram25_checked : box27014_10_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram25_run (by decide +kernel)

private def box27014_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram24_right.bind (run row27014Orientation.signs 12 0x423142603240321042969253426121606140936461436340))).map Grid.toRows)
private def box27014_10_gram26_run0 : Option (Grid 12) := box27014_10_gram26_run0Rows.map Grid.ofRows
private theorem box27014_10_gram26_run0_eq : (box27014_10_gram24_right.bind (run row27014Orientation.signs 12 0x423142603240321042969253426121606140936461436340)) = box27014_10_gram26_run0 := by decide +kernel

private theorem box27014_10_gram26_run : box27014_10_gram24_right.bind (run row27014Orientation.signs 12 0x423142603240321042969253426121606140936461436340) = box27014_10_gram26_run0 :=
  box27014_10_gram26_run0_eq

def box27014_10_gram26 : Tree 12 := .close 12 0x423142603240321042969253426121606140936461436340
private theorem box27014_10_gram26_checked : box27014_10_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram24_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram26_run (by decide +kernel)

def box27014_10_gram24 : Tree 12 := .split 1 0x9062 4 6 (-139059443395828) box27014_10_gram25 box27014_10_gram26
private theorem box27014_10_gram24_checked : box27014_10_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram24_run box27014_10_gram24_left_eq box27014_10_gram24_right_eq box27014_10_gram25_checked box27014_10_gram26_checked

private def box27014_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram23_right.bind (run row27014Orientation.signs 7 0x1086804242313280218080438460))).map Grid.toRows)
private def box27014_10_gram27_run0 : Option (Grid 12) := box27014_10_gram27_run0Rows.map Grid.ofRows
private theorem box27014_10_gram27_run0_eq : (box27014_10_gram23_right.bind (run row27014Orientation.signs 7 0x1086804242313280218080438460)) = box27014_10_gram27_run0 := by decide +kernel

private theorem box27014_10_gram27_run : box27014_10_gram23_right.bind (run row27014Orientation.signs 7 0x1086804242313280218080438460) = box27014_10_gram27_run0 :=
  box27014_10_gram27_run0_eq

def box27014_10_gram27 : Tree 12 := .close 7 0x1086804242313280218080438460
private theorem box27014_10_gram27_checked : box27014_10_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram27_run (by decide +kernel)

def box27014_10_gram23 : Tree 12 := .split 1 0x4296 0 6 (159872813671207) box27014_10_gram24 box27014_10_gram27
private theorem box27014_10_gram23_checked : box27014_10_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram23_run box27014_10_gram23_left_eq box27014_10_gram23_right_eq box27014_10_gram24_checked box27014_10_gram27_checked

def box27014_10_gram17 : Tree 12 := .split 0 0x0 4 6 (-161990188302143) box27014_10_gram18 box27014_10_gram23
private theorem box27014_10_gram17_checked : box27014_10_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram17_run box27014_10_gram17_left_eq box27014_10_gram17_right_eq box27014_10_gram18_checked box27014_10_gram23_checked

def box27014_10_gram1 : Tree 12 := .split 0 0x0 0 6 (117104441560220) box27014_10_gram2 box27014_10_gram17
private theorem box27014_10_gram1_checked : box27014_10_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram1_run box27014_10_gram1_left_eq box27014_10_gram1_right_eq box27014_10_gram2_checked box27014_10_gram17_checked

private theorem box27014_10_gram28_run : box27014_10_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram0_right

private def box27014_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram0_right 0 0 0 6 (112253271514016) false).map Grid.toRows)
private def box27014_10_gram28_left : Option (Grid 12) := box27014_10_gram28_leftRows.map Grid.ofRows
private theorem box27014_10_gram28_left_eq : splitChild? row27014Orientation.signs box27014_10_gram0_right 0 0 0 6 (112253271514016) false = box27014_10_gram28_left := by decide +kernel

private def box27014_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram0_right 0 0 0 6 (112253271514016) true).map Grid.toRows)
private def box27014_10_gram28_right : Option (Grid 12) := box27014_10_gram28_rightRows.map Grid.ofRows
private theorem box27014_10_gram28_right_eq : splitChild? row27014Orientation.signs box27014_10_gram0_right 0 0 0 6 (112253271514016) true = box27014_10_gram28_right := by decide +kernel

private theorem box27014_10_gram29_run : box27014_10_gram28_left.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram28_left :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram28_left

private def box27014_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram28_left 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27014_10_gram29_left : Option (Grid 12) := box27014_10_gram29_leftRows.map Grid.ofRows
private theorem box27014_10_gram29_left_eq : splitChild? row27014Orientation.signs box27014_10_gram28_left 0 0 4 6 (-70267208676881) false = box27014_10_gram29_left := by decide +kernel

private def box27014_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram28_left 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27014_10_gram29_right : Option (Grid 12) := box27014_10_gram29_rightRows.map Grid.ofRows
private theorem box27014_10_gram29_right_eq : splitChild? row27014Orientation.signs box27014_10_gram28_left 0 0 4 6 (-70267208676881) true = box27014_10_gram29_right := by decide +kernel

private def box27014_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_10_gram30_run0 : Option (Grid 12) := box27014_10_gram30_run0Rows.map Grid.ofRows
private theorem box27014_10_gram30_run0_eq : (box27014_10_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_10_gram30_run0 := by decide +kernel

private theorem box27014_10_gram30_run : box27014_10_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_10_gram30_run0 :=
  box27014_10_gram30_run0_eq

private def box27014_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram30_run0 0 0 0 6 (71910484426131) false).map Grid.toRows)
private def box27014_10_gram30_left : Option (Grid 12) := box27014_10_gram30_leftRows.map Grid.ofRows
private theorem box27014_10_gram30_left_eq : splitChild? row27014Orientation.signs box27014_10_gram30_run0 0 0 0 6 (71910484426131) false = box27014_10_gram30_left := by decide +kernel

private def box27014_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram30_run0 0 0 0 6 (71910484426131) true).map Grid.toRows)
private def box27014_10_gram30_right : Option (Grid 12) := box27014_10_gram30_rightRows.map Grid.ofRows
private theorem box27014_10_gram30_right_eq : splitChild? row27014Orientation.signs box27014_10_gram30_run0 0 0 0 6 (71910484426131) true = box27014_10_gram30_right := by decide +kernel

private def box27014_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram30_left.bind (run row27014Orientation.signs 20 0x50425041423154602160654061402130652054203210605250425061423154604260216061406520))).map Grid.toRows)
private def box27014_10_gram31_run0 : Option (Grid 12) := box27014_10_gram31_run0Rows.map Grid.ofRows
private theorem box27014_10_gram31_run0_eq : (box27014_10_gram30_left.bind (run row27014Orientation.signs 20 0x50425041423154602160654061402130652054203210605250425061423154604260216061406520)) = box27014_10_gram31_run0 := by decide +kernel

private theorem box27014_10_gram31_run : box27014_10_gram30_left.bind (run row27014Orientation.signs 20 0x50425041423154602160654061402130652054203210605250425061423154604260216061406520) = box27014_10_gram31_run0 :=
  box27014_10_gram31_run0_eq

def box27014_10_gram31 : Tree 12 := .close 20 0x50425041423154602160654061402130652054203210605250425061423154604260216061406520
private theorem box27014_10_gram31_checked : box27014_10_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram31_run (by decide +kernel)

private def box27014_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram30_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_10_gram32_run0 : Option (Grid 12) := box27014_10_gram32_run0Rows.map Grid.ofRows
private theorem box27014_10_gram32_run0_eq : (box27014_10_gram30_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_10_gram32_run0 := by decide +kernel

private theorem box27014_10_gram32_run : box27014_10_gram30_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_10_gram32_run0 :=
  box27014_10_gram32_run0_eq

private def box27014_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram32_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27014_10_gram32_left : Option (Grid 12) := box27014_10_gram32_leftRows.map Grid.ofRows
private theorem box27014_10_gram32_left_eq : splitChild? row27014Orientation.signs box27014_10_gram32_run0 0 0 4 6 (-93197953583197) false = box27014_10_gram32_left := by decide +kernel

private def box27014_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram32_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27014_10_gram32_right : Option (Grid 12) := box27014_10_gram32_rightRows.map Grid.ofRows
private theorem box27014_10_gram32_right_eq : splitChild? row27014Orientation.signs box27014_10_gram32_run0 0 0 4 6 (-93197953583197) true = box27014_10_gram32_right := by decide +kernel

private def box27014_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram32_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140))).map Grid.toRows)
private def box27014_10_gram33_run0 : Option (Grid 12) := box27014_10_gram33_run0Rows.map Grid.ofRows
private theorem box27014_10_gram33_run0_eq : (box27014_10_gram32_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140)) = box27014_10_gram33_run0 := by decide +kernel

private theorem box27014_10_gram33_run : box27014_10_gram32_left.bind (run row27014Orientation.signs 7 0x9031913093649164906463406140) = box27014_10_gram33_run0 :=
  box27014_10_gram33_run0_eq

def box27014_10_gram33 : Tree 12 := .close 7 0x9031913093649164906463406140
private theorem box27014_10_gram33_checked : box27014_10_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram33_run (by decide +kernel)

private def box27014_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram32_right.bind (run row27014Orientation.signs 7 0x4062423142303210429621606140))).map Grid.toRows)
private def box27014_10_gram34_run0 : Option (Grid 12) := box27014_10_gram34_run0Rows.map Grid.ofRows
private theorem box27014_10_gram34_run0_eq : (box27014_10_gram32_right.bind (run row27014Orientation.signs 7 0x4062423142303210429621606140)) = box27014_10_gram34_run0 := by decide +kernel

private theorem box27014_10_gram34_run : box27014_10_gram32_right.bind (run row27014Orientation.signs 7 0x4062423142303210429621606140) = box27014_10_gram34_run0 :=
  box27014_10_gram34_run0_eq

def box27014_10_gram34 : Tree 12 := .close 7 0x4062423142303210429621606140
private theorem box27014_10_gram34_checked : box27014_10_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram34_run (by decide +kernel)

def box27014_10_gram32 : Tree 12 := .split 1 0x9062 4 6 (-93197953583197) box27014_10_gram33 box27014_10_gram34
private theorem box27014_10_gram32_checked : box27014_10_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram30_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram32_run box27014_10_gram32_left_eq box27014_10_gram32_right_eq box27014_10_gram33_checked box27014_10_gram34_checked

def box27014_10_gram30 : Tree 12 := .split 3 0x429661436340 0 6 (71910484426131) box27014_10_gram31 box27014_10_gram32
private theorem box27014_10_gram30_checked : box27014_10_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram29_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram30_run box27014_10_gram30_left_eq box27014_10_gram30_right_eq box27014_10_gram31_checked box27014_10_gram32_checked

private def box27014_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram29_right.bind (run row27014Orientation.signs 32 0xa8b992659143605293415041546065406520914360529341504154606540652091436052934150415460654065206052504154606540652050415460654065209143605293415041546065406520914360529341504154606540652091435062605293415460654065209143506260529341546065406520914350626052546065406520936461435062605265406340))).map Grid.toRows)
private def box27014_10_gram35_run0 : Option (Grid 12) := box27014_10_gram35_run0Rows.map Grid.ofRows
private theorem box27014_10_gram35_run0_eq : (box27014_10_gram29_right.bind (run row27014Orientation.signs 32 0xa8b992659143605293415041546065406520914360529341504154606540652091436052934150415460654065206052504154606540652050415460654065209143605293415041546065406520914360529341504154606540652091435062605293415460654065209143506260529341546065406520914350626052546065406520936461435062605265406340)) = box27014_10_gram35_run0 := by decide +kernel

private def box27014_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram35_run0.bind (run row27014Orientation.signs 32 0xa8b9926591436052934150415460654065209143605293415041546065406520914360529341504154606540652060525041546065406520504154606540652091436052934150415460654065209143))).map Grid.toRows)
private def box27014_10_gram35_run32 : Option (Grid 12) := box27014_10_gram35_run32Rows.map Grid.ofRows
private theorem box27014_10_gram35_run32_eq : (box27014_10_gram35_run0.bind (run row27014Orientation.signs 32 0xa8b9926591436052934150415460654065209143605293415041546065406520914360529341504154606540652060525041546065406520504154606540652091436052934150415460654065209143)) = box27014_10_gram35_run32 := by decide +kernel

private def box27014_10_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram35_run32.bind (run row27014Orientation.signs 8 0xa8b99265914360529341504154606540))).map Grid.toRows)
private def box27014_10_gram35_run64 : Option (Grid 12) := box27014_10_gram35_run64Rows.map Grid.ofRows
private theorem box27014_10_gram35_run64_eq : (box27014_10_gram35_run32.bind (run row27014Orientation.signs 8 0xa8b99265914360529341504154606540)) = box27014_10_gram35_run64 := by decide +kernel

private theorem box27014_10_gram35_run : box27014_10_gram29_right.bind (run row27014Orientation.signs 72 0xa8b992659143605293415041546065406520914360529341504154606540652091436052934150415460654065206052504154606540652050415460654065209143605293415041546065406520914360529341504154606540652091435062605293415460654065209143506260529341546065406520914350626052546065406520936461435062605265406340) = box27014_10_gram35_run64 :=
  run_from_eq row27014Orientation.signs 32 40 0xa8b992659143605293415041546065406520914360529341504154606540652091436052934150415460654065206052504154606540652050415460654065209143605293415041546065406520914360529341504154606540652091435062605293415460654065209143506260529341546065406520914350626052546065406520936461435062605265406340 box27014_10_gram35_run0_eq (run_from_eq row27014Orientation.signs 32 8 0xa8b9926591436052934150415460654065209143605293415041546065406520914360529341504154606540652060525041546065406520504154606540652091436052934150415460654065209143 box27014_10_gram35_run32_eq (box27014_10_gram35_run64_eq))

private def box27014_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram35_run64 0 0 0 6 (84396498786757) false).map Grid.toRows)
private def box27014_10_gram35_left : Option (Grid 12) := box27014_10_gram35_leftRows.map Grid.ofRows
private theorem box27014_10_gram35_left_eq : splitChild? row27014Orientation.signs box27014_10_gram35_run64 0 0 0 6 (84396498786757) false = box27014_10_gram35_left := by decide +kernel

private def box27014_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram35_run64 0 0 0 6 (84396498786757) true).map Grid.toRows)
private def box27014_10_gram35_right : Option (Grid 12) := box27014_10_gram35_rightRows.map Grid.ofRows
private theorem box27014_10_gram35_right_eq : splitChild? row27014Orientation.signs box27014_10_gram35_run64 0 0 0 6 (84396498786757) true = box27014_10_gram35_right := by decide +kernel

private def box27014_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram35_left.bind (run row27014Orientation.signs 27 0x9043906293526052954193415460526092503250954065409140652052a6905395629062506260529341534190415460526065406520))).map Grid.toRows)
private def box27014_10_gram36_run0 : Option (Grid 12) := box27014_10_gram36_run0Rows.map Grid.ofRows
private theorem box27014_10_gram36_run0_eq : (box27014_10_gram35_left.bind (run row27014Orientation.signs 27 0x9043906293526052954193415460526092503250954065409140652052a6905395629062506260529341534190415460526065406520)) = box27014_10_gram36_run0 := by decide +kernel

private theorem box27014_10_gram36_run : box27014_10_gram35_left.bind (run row27014Orientation.signs 27 0x9043906293526052954193415460526092503250954065409140652052a6905395629062506260529341534190415460526065406520) = box27014_10_gram36_run0 :=
  box27014_10_gram36_run0_eq

def box27014_10_gram36 : Tree 12 := .close 27 0x9043906293526052954193415460526092503250954065409140652052a6905395629062506260529341534190415460526065406520
private theorem box27014_10_gram36_checked : box27014_10_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram36_run (by decide +kernel)

private def box27014_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram35_right.bind (run row27014Orientation.signs 28 0x3194935095409586905395629362906285325041546065406520321085a652a6927676819861904150415460216021506540634061406520))).map Grid.toRows)
private def box27014_10_gram37_run0 : Option (Grid 12) := box27014_10_gram37_run0Rows.map Grid.ofRows
private theorem box27014_10_gram37_run0_eq : (box27014_10_gram35_right.bind (run row27014Orientation.signs 28 0x3194935095409586905395629362906285325041546065406520321085a652a6927676819861904150415460216021506540634061406520)) = box27014_10_gram37_run0 := by decide +kernel

private theorem box27014_10_gram37_run : box27014_10_gram35_right.bind (run row27014Orientation.signs 28 0x3194935095409586905395629362906285325041546065406520321085a652a6927676819861904150415460216021506540634061406520) = box27014_10_gram37_run0 :=
  box27014_10_gram37_run0_eq

def box27014_10_gram37 : Tree 12 := .close 28 0x3194935095409586905395629362906285325041546065406520321085a652a6927676819861904150415460216021506540634061406520
private theorem box27014_10_gram37_checked : box27014_10_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram37_run (by decide +kernel)

def box27014_10_gram35 : Tree 12 := .split 72 0xa8b992659143605293415041546065406520914360529341504154606540652091436052934150415460654065206052504154606540652050415460654065209143605293415041546065406520914360529341504154606540652091435062605293415460654065209143506260529341546065406520914350626052546065406520936461435062605265406340 0 6 (84396498786757) box27014_10_gram36 box27014_10_gram37
private theorem box27014_10_gram35_checked : box27014_10_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram35_run box27014_10_gram35_left_eq box27014_10_gram35_right_eq box27014_10_gram36_checked box27014_10_gram37_checked

def box27014_10_gram29 : Tree 12 := .split 0 0x0 4 6 (-70267208676881) box27014_10_gram30 box27014_10_gram35
private theorem box27014_10_gram29_checked : box27014_10_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram28_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram29_run box27014_10_gram29_left_eq box27014_10_gram29_right_eq box27014_10_gram30_checked box27014_10_gram35_checked

private theorem box27014_10_gram38_run : box27014_10_gram28_right.bind (run row27014Orientation.signs 0 0x0) = box27014_10_gram28_right :=
  run_from_zero row27014Orientation.signs 0 box27014_10_gram28_right

private def box27014_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram28_right 0 0 4 6 (-70267208676881) false).map Grid.toRows)
private def box27014_10_gram38_left : Option (Grid 12) := box27014_10_gram38_leftRows.map Grid.ofRows
private theorem box27014_10_gram38_left_eq : splitChild? row27014Orientation.signs box27014_10_gram28_right 0 0 4 6 (-70267208676881) false = box27014_10_gram38_left := by decide +kernel

private def box27014_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram28_right 0 0 4 6 (-70267208676881) true).map Grid.toRows)
private def box27014_10_gram38_right : Option (Grid 12) := box27014_10_gram38_rightRows.map Grid.ofRows
private theorem box27014_10_gram38_right_eq : splitChild? row27014Orientation.signs box27014_10_gram28_right 0 0 4 6 (-70267208676881) true = box27014_10_gram38_right := by decide +kernel

private def box27014_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram38_left.bind (run row27014Orientation.signs 4 0x4296614360436340))).map Grid.toRows)
private def box27014_10_gram39_run0 : Option (Grid 12) := box27014_10_gram39_run0Rows.map Grid.ofRows
private theorem box27014_10_gram39_run0_eq : (box27014_10_gram38_left.bind (run row27014Orientation.signs 4 0x4296614360436340)) = box27014_10_gram39_run0 := by decide +kernel

private theorem box27014_10_gram39_run : box27014_10_gram38_left.bind (run row27014Orientation.signs 4 0x4296614360436340) = box27014_10_gram39_run0 :=
  box27014_10_gram39_run0_eq

private def box27014_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram39_run0 0 0 0 6 (150531771242852) false).map Grid.toRows)
private def box27014_10_gram39_left : Option (Grid 12) := box27014_10_gram39_leftRows.map Grid.ofRows
private theorem box27014_10_gram39_left_eq : splitChild? row27014Orientation.signs box27014_10_gram39_run0 0 0 0 6 (150531771242852) false = box27014_10_gram39_left := by decide +kernel

private def box27014_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram39_run0 0 0 0 6 (150531771242852) true).map Grid.toRows)
private def box27014_10_gram39_right : Option (Grid 12) := box27014_10_gram39_rightRows.map Grid.ofRows
private theorem box27014_10_gram39_right_eq : splitChild? row27014Orientation.signs box27014_10_gram39_run0 0 0 0 6 (150531771242852) true = box27014_10_gram39_right := by decide +kernel

private def box27014_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram39_left.bind (run row27014Orientation.signs 4 0x9062421021606140))).map Grid.toRows)
private def box27014_10_gram40_run0 : Option (Grid 12) := box27014_10_gram40_run0Rows.map Grid.ofRows
private theorem box27014_10_gram40_run0_eq : (box27014_10_gram39_left.bind (run row27014Orientation.signs 4 0x9062421021606140)) = box27014_10_gram40_run0 := by decide +kernel

private theorem box27014_10_gram40_run : box27014_10_gram39_left.bind (run row27014Orientation.signs 4 0x9062421021606140) = box27014_10_gram40_run0 :=
  box27014_10_gram40_run0_eq

private def box27014_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram40_run0 0 0 4 6 (-93197953583197) false).map Grid.toRows)
private def box27014_10_gram40_left : Option (Grid 12) := box27014_10_gram40_leftRows.map Grid.ofRows
private theorem box27014_10_gram40_left_eq : splitChild? row27014Orientation.signs box27014_10_gram40_run0 0 0 4 6 (-93197953583197) false = box27014_10_gram40_left := by decide +kernel

private def box27014_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram40_run0 0 0 4 6 (-93197953583197) true).map Grid.toRows)
private def box27014_10_gram40_right : Option (Grid 12) := box27014_10_gram40_rightRows.map Grid.ofRows
private theorem box27014_10_gram40_right_eq : splitChild? row27014Orientation.signs box27014_10_gram40_run0 0 0 4 6 (-93197953583197) true = box27014_10_gram40_right := by decide +kernel

private def box27014_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram40_left.bind (run row27014Orientation.signs 5 0x40626042423121606140))).map Grid.toRows)
private def box27014_10_gram41_run0 : Option (Grid 12) := box27014_10_gram41_run0Rows.map Grid.ofRows
private theorem box27014_10_gram41_run0_eq : (box27014_10_gram40_left.bind (run row27014Orientation.signs 5 0x40626042423121606140)) = box27014_10_gram41_run0 := by decide +kernel

private theorem box27014_10_gram41_run : box27014_10_gram40_left.bind (run row27014Orientation.signs 5 0x40626042423121606140) = box27014_10_gram41_run0 :=
  box27014_10_gram41_run0_eq

def box27014_10_gram41 : Tree 12 := .close 5 0x40626042423121606140
private theorem box27014_10_gram41_checked : box27014_10_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram41_run (by decide +kernel)

private def box27014_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140))).map Grid.toRows)
private def box27014_10_gram42_run0 : Option (Grid 12) := box27014_10_gram42_run0Rows.map Grid.ofRows
private theorem box27014_10_gram42_run0_eq : (box27014_10_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140)) = box27014_10_gram42_run0 := by decide +kernel

private theorem box27014_10_gram42_run : box27014_10_gram40_right.bind (run row27014Orientation.signs 6 0x913093109364916490646140) = box27014_10_gram42_run0 :=
  box27014_10_gram42_run0_eq

def box27014_10_gram42 : Tree 12 := .close 6 0x913093109364916490646140
private theorem box27014_10_gram42_checked : box27014_10_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram42_run (by decide +kernel)

def box27014_10_gram40 : Tree 12 := .split 4 0x9062421021606140 4 6 (-93197953583197) box27014_10_gram41 box27014_10_gram42
private theorem box27014_10_gram40_checked : box27014_10_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram40_run box27014_10_gram40_left_eq box27014_10_gram40_right_eq box27014_10_gram41_checked box27014_10_gram42_checked

private def box27014_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram39_right.bind (run row27014Orientation.signs 11 0x10868042604242313280218042108463806221606340))).map Grid.toRows)
private def box27014_10_gram43_run0 : Option (Grid 12) := box27014_10_gram43_run0Rows.map Grid.ofRows
private theorem box27014_10_gram43_run0_eq : (box27014_10_gram39_right.bind (run row27014Orientation.signs 11 0x10868042604242313280218042108463806221606340)) = box27014_10_gram43_run0 := by decide +kernel

private theorem box27014_10_gram43_run : box27014_10_gram39_right.bind (run row27014Orientation.signs 11 0x10868042604242313280218042108463806221606340) = box27014_10_gram43_run0 :=
  box27014_10_gram43_run0_eq

def box27014_10_gram43 : Tree 12 := .close 11 0x10868042604242313280218042108463806221606340
private theorem box27014_10_gram43_checked : box27014_10_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram43_run (by decide +kernel)

def box27014_10_gram39 : Tree 12 := .split 4 0x4296614360436340 0 6 (150531771242852) box27014_10_gram40 box27014_10_gram43
private theorem box27014_10_gram39_checked : box27014_10_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box27014_10_gram39_run box27014_10_gram39_left_eq box27014_10_gram39_right_eq box27014_10_gram40_checked box27014_10_gram43_checked

private def box27014_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram38_right.bind (run row27014Orientation.signs 18 0x934191439341914393419143934191439341914392769364768161409064614360436340))).map Grid.toRows)
private def box27014_10_gram44_run0 : Option (Grid 12) := box27014_10_gram44_run0Rows.map Grid.ofRows
private theorem box27014_10_gram44_run0_eq : (box27014_10_gram38_right.bind (run row27014Orientation.signs 18 0x934191439341914393419143934191439341914392769364768161409064614360436340)) = box27014_10_gram44_run0 := by decide +kernel

private theorem box27014_10_gram44_run : box27014_10_gram38_right.bind (run row27014Orientation.signs 18 0x934191439341914393419143934191439341914392769364768161409064614360436340) = box27014_10_gram44_run0 :=
  box27014_10_gram44_run0_eq

private def box27014_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram44_run0 0 0 0 6 (137763029368159) false).map Grid.toRows)
private def box27014_10_gram44_left : Option (Grid 12) := box27014_10_gram44_leftRows.map Grid.ofRows
private theorem box27014_10_gram44_left_eq : splitChild? row27014Orientation.signs box27014_10_gram44_run0 0 0 0 6 (137763029368159) false = box27014_10_gram44_left := by decide +kernel

private def box27014_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_10_gram44_run0 0 0 0 6 (137763029368159) true).map Grid.toRows)
private def box27014_10_gram44_right : Option (Grid 12) := box27014_10_gram44_rightRows.map Grid.ofRows
private theorem box27014_10_gram44_right_eq : splitChild? row27014Orientation.signs box27014_10_gram44_run0 0 0 0 6 (137763029368159) true = box27014_10_gram44_right := by decide +kernel

private def box27014_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram44_left.bind (run row27014Orientation.signs 20 0x93419340914090439031931091439341903191409310906293419031914092769062768190316140))).map Grid.toRows)
private def box27014_10_gram45_run0 : Option (Grid 12) := box27014_10_gram45_run0Rows.map Grid.ofRows
private theorem box27014_10_gram45_run0_eq : (box27014_10_gram44_left.bind (run row27014Orientation.signs 20 0x93419340914090439031931091439341903191409310906293419031914092769062768190316140)) = box27014_10_gram45_run0 := by decide +kernel

private theorem box27014_10_gram45_run : box27014_10_gram44_left.bind (run row27014Orientation.signs 20 0x93419340914090439031931091439341903191409310906293419031914092769062768190316140) = box27014_10_gram45_run0 :=
  box27014_10_gram45_run0_eq

def box27014_10_gram45 : Tree 12 := .close 20 0x93419340914090439031931091439341903191409310906293419031914092769062768190316140
private theorem box27014_10_gram45_checked : box27014_10_gram45.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27014_10_gram45_run (by decide +kernel)

private def box27014_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_10_gram44_right.bind (run row27014Orientation.signs 22 0x8094846380638462906260429861426063406140643064209276764260424260423032104296218661406430))).map Grid.toRows)
private def box27014_10_gram46_run0 : Option (Grid 12) := box27014_10_gram46_run0Rows.map Grid.ofRows
private theorem box27014_10_gram46_run0_eq : (box27014_10_gram44_right.bind (run row27014Orientation.signs 22 0x8094846380638462906260429861426063406140643064209276764260424260423032104296218661406430)) = box27014_10_gram46_run0 := by decide +kernel

private theorem box27014_10_gram46_run : box27014_10_gram44_right.bind (run row27014Orientation.signs 22 0x8094846380638462906260429861426063406140643064209276764260424260423032104296218661406430) = box27014_10_gram46_run0 :=
  box27014_10_gram46_run0_eq

def box27014_10_gram46 : Tree 12 := .close 22 0x8094846380638462906260429861426063406140643064209276764260424260423032104296218661406430
private theorem box27014_10_gram46_checked : box27014_10_gram46.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27014_10_gram46_run (by decide +kernel)

def box27014_10_gram44 : Tree 12 := .split 18 0x934191439341914393419143934191439341914392769364768161409064614360436340 0 6 (137763029368159) box27014_10_gram45 box27014_10_gram46
private theorem box27014_10_gram44_checked : box27014_10_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram44_run box27014_10_gram44_left_eq box27014_10_gram44_right_eq box27014_10_gram45_checked box27014_10_gram46_checked

def box27014_10_gram38 : Tree 12 := .split 0 0x0 4 6 (-70267208676881) box27014_10_gram39 box27014_10_gram44
private theorem box27014_10_gram38_checked : box27014_10_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram38_run box27014_10_gram38_left_eq box27014_10_gram38_right_eq box27014_10_gram39_checked box27014_10_gram44_checked

def box27014_10_gram28 : Tree 12 := .split 0 0x0 0 6 (112253271514016) box27014_10_gram29 box27014_10_gram38
private theorem box27014_10_gram28_checked : box27014_10_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_10_gram28_run box27014_10_gram28_left_eq box27014_10_gram28_right_eq box27014_10_gram29_checked box27014_10_gram38_checked

def box27014_10_gram0 : Tree 12 := .split 13 0x215092b7b28787b2502132802150b28761528052605285315021 4 6 (-116128698489512) box27014_10_gram1 box27014_10_gram28
private theorem box27014_10_gram0_checked : box27014_10_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_10_start = true :=
  Tree.checkToFrom_split_eq box27014_10_gram0_run box27014_10_gram0_left_eq box27014_10_gram0_right_eq box27014_10_gram1_checked box27014_10_gram28_checked

def box27014_10 : CoherenceTree 12 := .box box27014_10_gram0

theorem box27014_10_checked : box27014_10.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27014_10_gram0)
    box27014_10_start_eq box27014_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
