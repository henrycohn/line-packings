module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box17479_7_start : Option (Grid 12) := box17479_7_startRows.map Grid.ofRows
private theorem box17479_7_start_eq : (some (angleStart row17479Pattern row17479Cuts (206373934487043, 206743370393976))) = box17479_7_start := by decide +kernel

private def box17479_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_start.bind (run row17479Orientation.signs 4 0x94604031a8755082))).map Grid.toRows)
private def box17479_7_gram0_run0 : Option (Grid 12) := box17479_7_gram0_run0Rows.map Grid.ofRows
private theorem box17479_7_gram0_run0_eq : (box17479_7_start.bind (run row17479Orientation.signs 4 0x94604031a8755082)) = box17479_7_gram0_run0 := by decide +kernel

private theorem box17479_7_gram0_run : box17479_7_start.bind (run row17479Orientation.signs 4 0x94604031a8755082) = box17479_7_gram0_run0 :=
  box17479_7_gram0_run0_eq

private def box17479_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram0_run0 0 0 1 5 (116139792878994) false).map Grid.toRows)
private def box17479_7_gram0_left : Option (Grid 12) := box17479_7_gram0_leftRows.map Grid.ofRows
private theorem box17479_7_gram0_left_eq : splitChild? row17479Orientation.signs box17479_7_gram0_run0 0 0 1 5 (116139792878994) false = box17479_7_gram0_left := by decide +kernel

private def box17479_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram0_run0 0 0 1 5 (116139792878994) true).map Grid.toRows)
private def box17479_7_gram0_right : Option (Grid 12) := box17479_7_gram0_rightRows.map Grid.ofRows
private theorem box17479_7_gram0_right_eq : splitChild? row17479Orientation.signs box17479_7_gram0_run0 0 0 1 5 (116139792878994) true = box17479_7_gram0_right := by decide +kernel

private theorem box17479_7_gram1_run : box17479_7_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_7_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_7_gram0_left

private def box17479_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram0_left 0 0 0 5 (115383091528045) false).map Grid.toRows)
private def box17479_7_gram1_left : Option (Grid 12) := box17479_7_gram1_leftRows.map Grid.ofRows
private theorem box17479_7_gram1_left_eq : splitChild? row17479Orientation.signs box17479_7_gram0_left 0 0 0 5 (115383091528045) false = box17479_7_gram1_left := by decide +kernel

private def box17479_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram0_left 0 0 0 5 (115383091528045) true).map Grid.toRows)
private def box17479_7_gram1_right : Option (Grid 12) := box17479_7_gram1_rightRows.map Grid.ofRows
private theorem box17479_7_gram1_right_eq : splitChild? row17479Orientation.signs box17479_7_gram0_left 0 0 0 5 (115383091528045) true = box17479_7_gram1_right := by decide +kernel

private theorem box17479_7_gram2_run : box17479_7_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_7_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_7_gram1_left

private def box17479_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram1_left 0 0 1 5 (70838004121503) false).map Grid.toRows)
private def box17479_7_gram2_left : Option (Grid 12) := box17479_7_gram2_leftRows.map Grid.ofRows
private theorem box17479_7_gram2_left_eq : splitChild? row17479Orientation.signs box17479_7_gram1_left 0 0 1 5 (70838004121503) false = box17479_7_gram2_left := by decide +kernel

private def box17479_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram1_left 0 0 1 5 (70838004121503) true).map Grid.toRows)
private def box17479_7_gram2_right : Option (Grid 12) := box17479_7_gram2_rightRows.map Grid.ofRows
private theorem box17479_7_gram2_right_eq : splitChild? row17479Orientation.signs box17479_7_gram1_left 0 0 1 5 (70838004121503) true = box17479_7_gram2_right := by decide +kernel

private def box17479_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram2_left.bind (run row17479Orientation.signs 16 0x509695b4b9a495a194a1b541a5419460a1b451b491a4b154a154b581ba514051))).map Grid.toRows)
private def box17479_7_gram3_run0 : Option (Grid 12) := box17479_7_gram3_run0Rows.map Grid.ofRows
private theorem box17479_7_gram3_run0_eq : (box17479_7_gram2_left.bind (run row17479Orientation.signs 16 0x509695b4b9a495a194a1b541a5419460a1b451b491a4b154a154b581ba514051)) = box17479_7_gram3_run0 := by decide +kernel

private theorem box17479_7_gram3_run : box17479_7_gram2_left.bind (run row17479Orientation.signs 16 0x509695b4b9a495a194a1b541a5419460a1b451b491a4b154a154b581ba514051) = box17479_7_gram3_run0 :=
  box17479_7_gram3_run0_eq

def box17479_7_gram3 : Tree 12 := .close 16 0x509695b4b9a495a194a1b541a5419460a1b451b491a4b154a154b581ba514051
private theorem box17479_7_gram3_checked : box17479_7_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram3_run (by decide +kernel)

private theorem box17479_7_gram4_run : box17479_7_gram2_right.bind (run row17479Orientation.signs 0 0x0) = box17479_7_gram2_right :=
  run_from_zero row17479Orientation.signs 0 box17479_7_gram2_right

private def box17479_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram2_right 0 0 0 5 (70459653446028) false).map Grid.toRows)
private def box17479_7_gram4_left : Option (Grid 12) := box17479_7_gram4_leftRows.map Grid.ofRows
private theorem box17479_7_gram4_left_eq : splitChild? row17479Orientation.signs box17479_7_gram2_right 0 0 0 5 (70459653446028) false = box17479_7_gram4_left := by decide +kernel

private def box17479_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram2_right 0 0 0 5 (70459653446028) true).map Grid.toRows)
private def box17479_7_gram4_right : Option (Grid 12) := box17479_7_gram4_rightRows.map Grid.ofRows
private theorem box17479_7_gram4_right_eq : splitChild? row17479Orientation.signs box17479_7_gram2_right 0 0 0 5 (70459653446028) true = box17479_7_gram4_right := by decide +kernel

private def box17479_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150))).map Grid.toRows)
private def box17479_7_gram5_run0 : Option (Grid 12) := box17479_7_gram5_run0Rows.map Grid.ofRows
private theorem box17479_7_gram5_run0_eq : (box17479_7_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150)) = box17479_7_gram5_run0 := by decide +kernel

private theorem box17479_7_gram5_run : box17479_7_gram4_left.bind (run row17479Orientation.signs 13 0x9265956295329231213053203210915021303210926595602150) = box17479_7_gram5_run0 :=
  box17479_7_gram5_run0_eq

def box17479_7_gram5 : Tree 12 := .close 13 0x9265956295329231213053203210915021303210926595602150
private theorem box17479_7_gram5_checked : box17479_7_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram5_run (by decide +kernel)

private def box17479_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram4_right.bind (run row17479Orientation.signs 19 0xa175719571507130a297b28770959750a350915097a5a0959265956095a4a041946060524051))).map Grid.toRows)
private def box17479_7_gram6_run0 : Option (Grid 12) := box17479_7_gram6_run0Rows.map Grid.ofRows
private theorem box17479_7_gram6_run0_eq : (box17479_7_gram4_right.bind (run row17479Orientation.signs 19 0xa175719571507130a297b28770959750a350915097a5a0959265956095a4a041946060524051)) = box17479_7_gram6_run0 := by decide +kernel

private theorem box17479_7_gram6_run : box17479_7_gram4_right.bind (run row17479Orientation.signs 19 0xa175719571507130a297b28770959750a350915097a5a0959265956095a4a041946060524051) = box17479_7_gram6_run0 :=
  box17479_7_gram6_run0_eq

private def box17479_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram6_run0 0 0 1 5 (93488898500248) false).map Grid.toRows)
private def box17479_7_gram6_left : Option (Grid 12) := box17479_7_gram6_leftRows.map Grid.ofRows
private theorem box17479_7_gram6_left_eq : splitChild? row17479Orientation.signs box17479_7_gram6_run0 0 0 1 5 (93488898500248) false = box17479_7_gram6_left := by decide +kernel

private def box17479_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram6_run0 0 0 1 5 (93488898500248) true).map Grid.toRows)
private def box17479_7_gram6_right : Option (Grid 12) := box17479_7_gram6_rightRows.map Grid.ofRows
private theorem box17479_7_gram6_right_eq : splitChild? row17479Orientation.signs box17479_7_gram6_run0 0 0 1 5 (93488898500248) true = box17479_7_gram6_right := by decide +kernel

private def box17479_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram6_left.bind (run row17479Orientation.signs 22 0x51b9b9a751a7b195a1959175a5b495b1b971b571ba5197517150b9a7a1b571959175b154b581ba519751b541))).map Grid.toRows)
private def box17479_7_gram7_run0 : Option (Grid 12) := box17479_7_gram7_run0Rows.map Grid.ofRows
private theorem box17479_7_gram7_run0_eq : (box17479_7_gram6_left.bind (run row17479Orientation.signs 22 0x51b9b9a751a7b195a1959175a5b495b1b971b571ba5197517150b9a7a1b571959175b154b581ba519751b541)) = box17479_7_gram7_run0 := by decide +kernel

private theorem box17479_7_gram7_run : box17479_7_gram6_left.bind (run row17479Orientation.signs 22 0x51b9b9a751a7b195a1959175a5b495b1b971b571ba5197517150b9a7a1b571959175b154b581ba519751b541) = box17479_7_gram7_run0 :=
  box17479_7_gram7_run0_eq

def box17479_7_gram7 : Tree 12 := .close 22 0x51b9b9a751a7b195a1959175a5b495b1b971b571ba5197517150b9a7a1b571959175b154b581ba519751b541
private theorem box17479_7_gram7_checked : box17479_7_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram7_run (by decide +kernel)

private def box17479_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram6_right.bind (run row17479Orientation.signs 16 0x6193b382b27121303210a6906340213043103210a395a075a051405121505310))).map Grid.toRows)
private def box17479_7_gram8_run0 : Option (Grid 12) := box17479_7_gram8_run0Rows.map Grid.ofRows
private theorem box17479_7_gram8_run0_eq : (box17479_7_gram6_right.bind (run row17479Orientation.signs 16 0x6193b382b27121303210a6906340213043103210a395a075a051405121505310)) = box17479_7_gram8_run0 := by decide +kernel

private theorem box17479_7_gram8_run : box17479_7_gram6_right.bind (run row17479Orientation.signs 16 0x6193b382b27121303210a6906340213043103210a395a075a051405121505310) = box17479_7_gram8_run0 :=
  box17479_7_gram8_run0_eq

private def box17479_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram8_run0 0 0 0 5 (92921372487036) false).map Grid.toRows)
private def box17479_7_gram8_left : Option (Grid 12) := box17479_7_gram8_leftRows.map Grid.ofRows
private theorem box17479_7_gram8_left_eq : splitChild? row17479Orientation.signs box17479_7_gram8_run0 0 0 0 5 (92921372487036) false = box17479_7_gram8_left := by decide +kernel

private def box17479_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram8_run0 0 0 0 5 (92921372487036) true).map Grid.toRows)
private def box17479_7_gram8_right : Option (Grid 12) := box17479_7_gram8_rightRows.map Grid.ofRows
private theorem box17479_7_gram8_right_eq : splitChild? row17479Orientation.signs box17479_7_gram8_run0 0 0 0 5 (92921372487036) true = box17479_7_gram8_right := by decide +kernel

private def box17479_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram8_left.bind (run row17479Orientation.signs 4 0x50a7a09575909560))).map Grid.toRows)
private def box17479_7_gram9_run0 : Option (Grid 12) := box17479_7_gram9_run0Rows.map Grid.ofRows
private theorem box17479_7_gram9_run0_eq : (box17479_7_gram8_left.bind (run row17479Orientation.signs 4 0x50a7a09575909560)) = box17479_7_gram9_run0 := by decide +kernel

private theorem box17479_7_gram9_run : box17479_7_gram8_left.bind (run row17479Orientation.signs 4 0x50a7a09575909560) = box17479_7_gram9_run0 :=
  box17479_7_gram9_run0_eq

def box17479_7_gram9 : Tree 12 := .close 4 0x50a7a09575909560
private theorem box17479_7_gram9_checked : box17479_7_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram9_run (by decide +kernel)

private def box17479_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram8_right.bind (run row17479Orientation.signs 32 0x50a7a0967095a075a6b4b6a47592ba32b681b690a690869095609750645061503210b9a7b6a7a29797a5b685a07592658065b054b98398537692b3826052ba329832b571b27186514051b32195609750a6507650a25092507150615021505310))).map Grid.toRows)
private def box17479_7_gram10_run0 : Option (Grid 12) := box17479_7_gram10_run0Rows.map Grid.ofRows
private theorem box17479_7_gram10_run0_eq : (box17479_7_gram8_right.bind (run row17479Orientation.signs 32 0x50a7a0967095a075a6b4b6a47592ba32b681b690a690869095609750645061503210b9a7b6a7a29797a5b685a07592658065b054b98398537692b3826052ba329832b571b27186514051b32195609750a6507650a25092507150615021505310)) = box17479_7_gram10_run0 := by decide +kernel

private def box17479_7_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram10_run0.bind (run row17479Orientation.signs 16 0x50a7a0967095a075a6b4b6a47592ba32b681b690a69086909560975064506150))).map Grid.toRows)
private def box17479_7_gram10_run32 : Option (Grid 12) := box17479_7_gram10_run32Rows.map Grid.ofRows
private theorem box17479_7_gram10_run32_eq : (box17479_7_gram10_run0.bind (run row17479Orientation.signs 16 0x50a7a0967095a075a6b4b6a47592ba32b681b690a69086909560975064506150)) = box17479_7_gram10_run32 := by decide +kernel

private theorem box17479_7_gram10_run : box17479_7_gram8_right.bind (run row17479Orientation.signs 48 0x50a7a0967095a075a6b4b6a47592ba32b681b690a690869095609750645061503210b9a7b6a7a29797a5b685a07592658065b054b98398537692b3826052ba329832b571b27186514051b32195609750a6507650a25092507150615021505310) = box17479_7_gram10_run32 :=
  run_from_eq row17479Orientation.signs 32 16 0x50a7a0967095a075a6b4b6a47592ba32b681b690a690869095609750645061503210b9a7b6a7a29797a5b685a07592658065b054b98398537692b3826052ba329832b571b27186514051b32195609750a6507650a25092507150615021505310 box17479_7_gram10_run0_eq (box17479_7_gram10_run32_eq)

def box17479_7_gram10 : Tree 12 := .close 48 0x50a7a0967095a075a6b4b6a47592ba32b681b690a690869095609750645061503210b9a7b6a7a29797a5b685a07592658065b054b98398537692b3826052ba329832b571b27186514051b32195609750a6507650a25092507150615021505310
private theorem box17479_7_gram10_checked : box17479_7_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram10_run (by decide +kernel)

def box17479_7_gram8 : Tree 12 := .split 16 0x6193b382b27121303210a6906340213043103210a395a075a051405121505310 0 5 (92921372487036) box17479_7_gram9 box17479_7_gram10
private theorem box17479_7_gram8_checked : box17479_7_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram8_run box17479_7_gram8_left_eq box17479_7_gram8_right_eq box17479_7_gram9_checked box17479_7_gram10_checked

def box17479_7_gram6 : Tree 12 := .split 19 0xa175719571507130a297b28770959750a350915097a5a0959265956095a4a041946060524051 1 5 (93488898500248) box17479_7_gram7 box17479_7_gram8
private theorem box17479_7_gram6_checked : box17479_7_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram6_run box17479_7_gram6_left_eq box17479_7_gram6_right_eq box17479_7_gram7_checked box17479_7_gram8_checked

def box17479_7_gram4 : Tree 12 := .split 0 0x0 0 5 (70459653446028) box17479_7_gram5 box17479_7_gram6
private theorem box17479_7_gram4_checked : box17479_7_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram4_run box17479_7_gram4_left_eq box17479_7_gram4_right_eq box17479_7_gram5_checked box17479_7_gram6_checked

def box17479_7_gram2 : Tree 12 := .split 0 0x0 1 5 (70838004121503) box17479_7_gram3 box17479_7_gram4
private theorem box17479_7_gram2_checked : box17479_7_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram2_run box17479_7_gram2_left_eq box17479_7_gram2_right_eq box17479_7_gram3_checked box17479_7_gram4_checked

private def box17479_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram1_right.bind (run row17479Orientation.signs 3 0x403143104051))).map Grid.toRows)
private def box17479_7_gram11_run0 : Option (Grid 12) := box17479_7_gram11_run0Rows.map Grid.ofRows
private theorem box17479_7_gram11_run0_eq : (box17479_7_gram1_right.bind (run row17479Orientation.signs 3 0x403143104051)) = box17479_7_gram11_run0 := by decide +kernel

private theorem box17479_7_gram11_run : box17479_7_gram1_right.bind (run row17479Orientation.signs 3 0x403143104051) = box17479_7_gram11_run0 :=
  box17479_7_gram11_run0_eq

private def box17479_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram11_run0 0 0 1 5 (70838004121503) false).map Grid.toRows)
private def box17479_7_gram11_left : Option (Grid 12) := box17479_7_gram11_leftRows.map Grid.ofRows
private theorem box17479_7_gram11_left_eq : splitChild? row17479Orientation.signs box17479_7_gram11_run0 0 0 1 5 (70838004121503) false = box17479_7_gram11_left := by decide +kernel

private def box17479_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram11_run0 0 0 1 5 (70838004121503) true).map Grid.toRows)
private def box17479_7_gram11_right : Option (Grid 12) := box17479_7_gram11_rightRows.map Grid.ofRows
private theorem box17479_7_gram11_right_eq : splitChild? row17479Orientation.signs box17479_7_gram11_run0 0 0 1 5 (70838004121503) true = box17479_7_gram11_right := by decide +kernel

private def box17479_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram11_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17479_7_gram12_run0 : Option (Grid 12) := box17479_7_gram12_run0Rows.map Grid.ofRows
private theorem box17479_7_gram12_run0_eq : (box17479_7_gram11_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310)) = box17479_7_gram12_run0 := by decide +kernel

private theorem box17479_7_gram12_run : box17479_7_gram11_left.bind (run row17479Orientation.signs 9 0x946064509430431060524051504140314310) = box17479_7_gram12_run0 :=
  box17479_7_gram12_run0_eq

def box17479_7_gram12 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17479_7_gram12_checked : box17479_7_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram12_run (by decide +kernel)

private def box17479_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram11_right.bind (run row17479Orientation.signs 19 0x5041403143104031946043106052504140314310403143104031431040314310405140314310))).map Grid.toRows)
private def box17479_7_gram13_run0 : Option (Grid 12) := box17479_7_gram13_run0Rows.map Grid.ofRows
private theorem box17479_7_gram13_run0_eq : (box17479_7_gram11_right.bind (run row17479Orientation.signs 19 0x5041403143104031946043106052504140314310403143104031431040314310405140314310)) = box17479_7_gram13_run0 := by decide +kernel

private theorem box17479_7_gram13_run : box17479_7_gram11_right.bind (run row17479Orientation.signs 19 0x5041403143104031946043106052504140314310403143104031431040314310405140314310) = box17479_7_gram13_run0 :=
  box17479_7_gram13_run0_eq

private def box17479_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram13_run0 0 0 0 5 (147990942830612) false).map Grid.toRows)
private def box17479_7_gram13_left : Option (Grid 12) := box17479_7_gram13_leftRows.map Grid.ofRows
private theorem box17479_7_gram13_left_eq : splitChild? row17479Orientation.signs box17479_7_gram13_run0 0 0 0 5 (147990942830612) false = box17479_7_gram13_left := by decide +kernel

private def box17479_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram13_run0 0 0 0 5 (147990942830612) true).map Grid.toRows)
private def box17479_7_gram13_right : Option (Grid 12) := box17479_7_gram13_rightRows.map Grid.ofRows
private theorem box17479_7_gram13_right_eq : splitChild? row17479Orientation.signs box17479_7_gram13_run0 0 0 0 5 (147990942830612) true = box17479_7_gram13_right := by decide +kernel

private def box17479_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram13_left.bind (run row17479Orientation.signs 9 0x539090529265956090529265956060529540))).map Grid.toRows)
private def box17479_7_gram14_run0 : Option (Grid 12) := box17479_7_gram14_run0Rows.map Grid.ofRows
private theorem box17479_7_gram14_run0_eq : (box17479_7_gram13_left.bind (run row17479Orientation.signs 9 0x539090529265956090529265956060529540)) = box17479_7_gram14_run0 := by decide +kernel

private theorem box17479_7_gram14_run : box17479_7_gram13_left.bind (run row17479Orientation.signs 9 0x539090529265956090529265956060529540) = box17479_7_gram14_run0 :=
  box17479_7_gram14_run0_eq

private def box17479_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram14_run0 0 0 1 5 (95672061651097) false).map Grid.toRows)
private def box17479_7_gram14_left : Option (Grid 12) := box17479_7_gram14_leftRows.map Grid.ofRows
private theorem box17479_7_gram14_left_eq : splitChild? row17479Orientation.signs box17479_7_gram14_run0 0 0 1 5 (95672061651097) false = box17479_7_gram14_left := by decide +kernel

private def box17479_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram14_run0 0 0 1 5 (95672061651097) true).map Grid.toRows)
private def box17479_7_gram14_right : Option (Grid 12) := box17479_7_gram14_rightRows.map Grid.ofRows
private theorem box17479_7_gram14_right_eq : splitChild? row17479Orientation.signs box17479_7_gram14_run0 0 0 1 5 (95672061651097) true = box17479_7_gram14_right := by decide +kernel

private def box17479_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram14_left.bind (run row17479Orientation.signs 5 0x90659052953191505310))).map Grid.toRows)
private def box17479_7_gram15_run0 : Option (Grid 12) := box17479_7_gram15_run0Rows.map Grid.ofRows
private theorem box17479_7_gram15_run0_eq : (box17479_7_gram14_left.bind (run row17479Orientation.signs 5 0x90659052953191505310)) = box17479_7_gram15_run0 := by decide +kernel

private theorem box17479_7_gram15_run : box17479_7_gram14_left.bind (run row17479Orientation.signs 5 0x90659052953191505310) = box17479_7_gram15_run0 :=
  box17479_7_gram15_run0_eq

def box17479_7_gram15 : Tree 12 := .close 5 0x90659052953191505310
private theorem box17479_7_gram15_checked : box17479_7_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram14_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram15_run (by decide +kernel)

private theorem box17479_7_gram16_run : box17479_7_gram14_right.bind (run row17479Orientation.signs 0 0x0) = box17479_7_gram14_right :=
  run_from_zero row17479Orientation.signs 0 box17479_7_gram14_right

private def box17479_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram14_right 0 0 0 5 (131687017179328) false).map Grid.toRows)
private def box17479_7_gram16_left : Option (Grid 12) := box17479_7_gram16_leftRows.map Grid.ofRows
private theorem box17479_7_gram16_left_eq : splitChild? row17479Orientation.signs box17479_7_gram14_right 0 0 0 5 (131687017179328) false = box17479_7_gram16_left := by decide +kernel

private def box17479_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram14_right 0 0 0 5 (131687017179328) true).map Grid.toRows)
private def box17479_7_gram16_right : Option (Grid 12) := box17479_7_gram16_rightRows.map Grid.ofRows
private theorem box17479_7_gram16_right_eq : splitChild? row17479Orientation.signs box17479_7_gram14_right 0 0 0 5 (131687017179328) true = box17479_7_gram16_right := by decide +kernel

private def box17479_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram16_left.bind (run row17479Orientation.signs 9 0x935195315390956091509053605295605310))).map Grid.toRows)
private def box17479_7_gram17_run0 : Option (Grid 12) := box17479_7_gram17_run0Rows.map Grid.ofRows
private theorem box17479_7_gram17_run0_eq : (box17479_7_gram16_left.bind (run row17479Orientation.signs 9 0x935195315390956091509053605295605310)) = box17479_7_gram17_run0 := by decide +kernel

private theorem box17479_7_gram17_run : box17479_7_gram16_left.bind (run row17479Orientation.signs 9 0x935195315390956091509053605295605310) = box17479_7_gram17_run0 :=
  box17479_7_gram17_run0_eq

def box17479_7_gram17 : Tree 12 := .close 9 0x935195315390956091509053605295605310
private theorem box17479_7_gram17_checked : box17479_7_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram17_run (by decide +kernel)

private def box17479_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram16_right.bind (run row17479Orientation.signs 5 0x90659052953191505310))).map Grid.toRows)
private def box17479_7_gram18_run0 : Option (Grid 12) := box17479_7_gram18_run0Rows.map Grid.ofRows
private theorem box17479_7_gram18_run0_eq : (box17479_7_gram16_right.bind (run row17479Orientation.signs 5 0x90659052953191505310)) = box17479_7_gram18_run0 := by decide +kernel

private theorem box17479_7_gram18_run : box17479_7_gram16_right.bind (run row17479Orientation.signs 5 0x90659052953191505310) = box17479_7_gram18_run0 :=
  box17479_7_gram18_run0_eq

def box17479_7_gram18 : Tree 12 := .close 5 0x90659052953191505310
private theorem box17479_7_gram18_checked : box17479_7_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram18_run (by decide +kernel)

def box17479_7_gram16 : Tree 12 := .split 0 0x0 0 5 (131687017179328) box17479_7_gram17 box17479_7_gram18
private theorem box17479_7_gram16_checked : box17479_7_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram16_run box17479_7_gram16_left_eq box17479_7_gram16_right_eq box17479_7_gram17_checked box17479_7_gram18_checked

def box17479_7_gram14 : Tree 12 := .split 9 0x539090529265956090529265956060529540 1 5 (95672061651097) box17479_7_gram15 box17479_7_gram16
private theorem box17479_7_gram14_checked : box17479_7_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram14_run box17479_7_gram14_left_eq box17479_7_gram14_right_eq box17479_7_gram15_checked box17479_7_gram16_checked

private def box17479_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram13_right.bind (run row17479Orientation.signs 32 0x90529241504140319560946091604250615021509530943043109265619391439562635261526052504140319240324094305310431092654051403142502150954095304310))).map Grid.toRows)
private def box17479_7_gram19_run0 : Option (Grid 12) := box17479_7_gram19_run0Rows.map Grid.ofRows
private theorem box17479_7_gram19_run0_eq : (box17479_7_gram13_right.bind (run row17479Orientation.signs 32 0x90529241504140319560946091604250615021509530943043109265619391439562635261526052504140319240324094305310431092654051403142502150954095304310)) = box17479_7_gram19_run0 := by decide +kernel

private def box17479_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram19_run0.bind (run row17479Orientation.signs 3 0x905292415041))).map Grid.toRows)
private def box17479_7_gram19_run32 : Option (Grid 12) := box17479_7_gram19_run32Rows.map Grid.ofRows
private theorem box17479_7_gram19_run32_eq : (box17479_7_gram19_run0.bind (run row17479Orientation.signs 3 0x905292415041)) = box17479_7_gram19_run32 := by decide +kernel

private theorem box17479_7_gram19_run : box17479_7_gram13_right.bind (run row17479Orientation.signs 35 0x90529241504140319560946091604250615021509530943043109265619391439562635261526052504140319240324094305310431092654051403142502150954095304310) = box17479_7_gram19_run32 :=
  run_from_eq row17479Orientation.signs 32 3 0x90529241504140319560946091604250615021509530943043109265619391439562635261526052504140319240324094305310431092654051403142502150954095304310 box17479_7_gram19_run0_eq (box17479_7_gram19_run32_eq)

def box17479_7_gram19 : Tree 12 := .close 35 0x90529241504140319560946091604250615021509530943043109265619391439562635261526052504140319240324094305310431092654051403142502150954095304310
private theorem box17479_7_gram19_checked : box17479_7_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram19_run (by decide +kernel)

def box17479_7_gram13 : Tree 12 := .split 19 0x5041403143104031946043106052504140314310403143104031431040314310405140314310 0 5 (147990942830612) box17479_7_gram14 box17479_7_gram19
private theorem box17479_7_gram13_checked : box17479_7_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram13_run box17479_7_gram13_left_eq box17479_7_gram13_right_eq box17479_7_gram14_checked box17479_7_gram19_checked

def box17479_7_gram11 : Tree 12 := .split 3 0x403143104051 1 5 (70838004121503) box17479_7_gram12 box17479_7_gram13
private theorem box17479_7_gram11_checked : box17479_7_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram11_run box17479_7_gram11_left_eq box17479_7_gram11_right_eq box17479_7_gram12_checked box17479_7_gram13_checked

def box17479_7_gram1 : Tree 12 := .split 0 0x0 0 5 (115383091528045) box17479_7_gram2 box17479_7_gram11
private theorem box17479_7_gram1_checked : box17479_7_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram1_run box17479_7_gram1_left_eq box17479_7_gram1_right_eq box17479_7_gram2_checked box17479_7_gram11_checked

private def box17479_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram0_right.bind (run row17479Orientation.signs 9 0x32102130321021303210213032102185b581))).map Grid.toRows)
private def box17479_7_gram20_run0 : Option (Grid 12) := box17479_7_gram20_run0Rows.map Grid.ofRows
private theorem box17479_7_gram20_run0_eq : (box17479_7_gram0_right.bind (run row17479Orientation.signs 9 0x32102130321021303210213032102185b581)) = box17479_7_gram20_run0 := by decide +kernel

private theorem box17479_7_gram20_run : box17479_7_gram0_right.bind (run row17479Orientation.signs 9 0x32102130321021303210213032102185b581) = box17479_7_gram20_run0 :=
  box17479_7_gram20_run0_eq

private def box17479_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram20_run0 0 0 0 5 (119230528551198) false).map Grid.toRows)
private def box17479_7_gram20_left : Option (Grid 12) := box17479_7_gram20_leftRows.map Grid.ofRows
private theorem box17479_7_gram20_left_eq : splitChild? row17479Orientation.signs box17479_7_gram20_run0 0 0 0 5 (119230528551198) false = box17479_7_gram20_left := by decide +kernel

private def box17479_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram20_run0 0 0 0 5 (119230528551198) true).map Grid.toRows)
private def box17479_7_gram20_right : Option (Grid 12) := box17479_7_gram20_rightRows.map Grid.ofRows
private theorem box17479_7_gram20_right_eq : splitChild? row17479Orientation.signs box17479_7_gram20_run0 0 0 0 5 (119230528551198) true = box17479_7_gram20_right := by decide +kernel

private def box17479_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram20_left.bind (run row17479Orientation.signs 3 0x946040515120))).map Grid.toRows)
private def box17479_7_gram21_run0 : Option (Grid 12) := box17479_7_gram21_run0Rows.map Grid.ofRows
private theorem box17479_7_gram21_run0_eq : (box17479_7_gram20_left.bind (run row17479Orientation.signs 3 0x946040515120)) = box17479_7_gram21_run0 := by decide +kernel

private theorem box17479_7_gram21_run : box17479_7_gram20_left.bind (run row17479Orientation.signs 3 0x946040515120) = box17479_7_gram21_run0 :=
  box17479_7_gram21_run0_eq

private def box17479_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram21_run0 0 0 0 5 (77026054202709) false).map Grid.toRows)
private def box17479_7_gram21_left : Option (Grid 12) := box17479_7_gram21_leftRows.map Grid.ofRows
private theorem box17479_7_gram21_left_eq : splitChild? row17479Orientation.signs box17479_7_gram21_run0 0 0 0 5 (77026054202709) false = box17479_7_gram21_left := by decide +kernel

private def box17479_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram21_run0 0 0 0 5 (77026054202709) true).map Grid.toRows)
private def box17479_7_gram21_right : Option (Grid 12) := box17479_7_gram21_rightRows.map Grid.ofRows
private theorem box17479_7_gram21_right_eq : splitChild? row17479Orientation.signs box17479_7_gram21_run0 0 0 0 5 (77026054202709) true = box17479_7_gram21_right := by decide +kernel

private def box17479_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram21_left.bind (run row17479Orientation.signs 2 0x31202150))).map Grid.toRows)
private def box17479_7_gram22_run0 : Option (Grid 12) := box17479_7_gram22_run0Rows.map Grid.ofRows
private theorem box17479_7_gram22_run0_eq : (box17479_7_gram21_left.bind (run row17479Orientation.signs 2 0x31202150)) = box17479_7_gram22_run0 := by decide +kernel

private theorem box17479_7_gram22_run : box17479_7_gram21_left.bind (run row17479Orientation.signs 2 0x31202150) = box17479_7_gram22_run0 :=
  box17479_7_gram22_run0_eq

def box17479_7_gram22 : Tree 12 := .close 2 0x31202150
private theorem box17479_7_gram22_checked : box17479_7_gram22.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram22_run (by decide +kernel)

private def box17479_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram21_right.bind (run row17479Orientation.signs 19 0x43212130a39570954251a3505120321097a5a095956095402130321060524051a04121505310))).map Grid.toRows)
private def box17479_7_gram23_run0 : Option (Grid 12) := box17479_7_gram23_run0Rows.map Grid.ofRows
private theorem box17479_7_gram23_run0_eq : (box17479_7_gram21_right.bind (run row17479Orientation.signs 19 0x43212130a39570954251a3505120321097a5a095956095402130321060524051a04121505310)) = box17479_7_gram23_run0 := by decide +kernel

private theorem box17479_7_gram23_run : box17479_7_gram21_right.bind (run row17479Orientation.signs 19 0x43212130a39570954251a3505120321097a5a095956095402130321060524051a04121505310) = box17479_7_gram23_run0 :=
  box17479_7_gram23_run0_eq

private def box17479_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram23_run0 0 0 1 5 (144663884248129) false).map Grid.toRows)
private def box17479_7_gram23_left : Option (Grid 12) := box17479_7_gram23_leftRows.map Grid.ofRows
private theorem box17479_7_gram23_left_eq : splitChild? row17479Orientation.signs box17479_7_gram23_run0 0 0 1 5 (144663884248129) false = box17479_7_gram23_left := by decide +kernel

private def box17479_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram23_run0 0 0 1 5 (144663884248129) true).map Grid.toRows)
private def box17479_7_gram23_right : Option (Grid 12) := box17479_7_gram23_rightRows.map Grid.ofRows
private theorem box17479_7_gram23_right_eq : splitChild? row17479Orientation.signs box17479_7_gram23_run0 0 0 1 5 (144663884248129) true = box17479_7_gram23_right := by decide +kernel

private def box17479_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram23_left.bind (run row17479Orientation.signs 19 0xb6a7ba60b072b68176a96193a690a6506340b685a075a07286514321a2436152425140519150))).map Grid.toRows)
private def box17479_7_gram24_run0 : Option (Grid 12) := box17479_7_gram24_run0Rows.map Grid.ofRows
private theorem box17479_7_gram24_run0_eq : (box17479_7_gram23_left.bind (run row17479Orientation.signs 19 0xb6a7ba60b072b68176a96193a690a6506340b685a075a07286514321a2436152425140519150)) = box17479_7_gram24_run0 := by decide +kernel

private theorem box17479_7_gram24_run : box17479_7_gram23_left.bind (run row17479Orientation.signs 19 0xb6a7ba60b072b68176a96193a690a6506340b685a075a07286514321a2436152425140519150) = box17479_7_gram24_run0 :=
  box17479_7_gram24_run0_eq

private def box17479_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram24_run0 0 0 0 5 (98128291376953) false).map Grid.toRows)
private def box17479_7_gram24_left : Option (Grid 12) := box17479_7_gram24_leftRows.map Grid.ofRows
private theorem box17479_7_gram24_left_eq : splitChild? row17479Orientation.signs box17479_7_gram24_run0 0 0 0 5 (98128291376953) false = box17479_7_gram24_left := by decide +kernel

private def box17479_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram24_run0 0 0 0 5 (98128291376953) true).map Grid.toRows)
private def box17479_7_gram24_right : Option (Grid 12) := box17479_7_gram24_rightRows.map Grid.ofRows
private theorem box17479_7_gram24_right_eq : splitChild? row17479Orientation.signs box17479_7_gram24_run0 0 0 0 5 (98128291376953) true = box17479_7_gram24_right := by decide +kernel

private def box17479_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram24_left.bind (run row17479Orientation.signs 5 0x50a7a095709575909560))).map Grid.toRows)
private def box17479_7_gram25_run0 : Option (Grid 12) := box17479_7_gram25_run0Rows.map Grid.ofRows
private theorem box17479_7_gram25_run0_eq : (box17479_7_gram24_left.bind (run row17479Orientation.signs 5 0x50a7a095709575909560)) = box17479_7_gram25_run0 := by decide +kernel

private theorem box17479_7_gram25_run : box17479_7_gram24_left.bind (run row17479Orientation.signs 5 0x50a7a095709575909560) = box17479_7_gram25_run0 :=
  box17479_7_gram25_run0_eq

def box17479_7_gram25 : Tree 12 := .close 5 0x50a7a095709575909560
private theorem box17479_7_gram25_checked : box17479_7_gram25.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram25_run (by decide +kernel)

private def box17479_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram24_right.bind (run row17479Orientation.signs 32 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832843291324251432186a0a690ba60956021303210a29797a5a395a0957095a07592658065a8b44253605284324251b0514321ba60956097507650925021505310))).map Grid.toRows)
private def box17479_7_gram26_run0 : Option (Grid 12) := box17479_7_gram26_run0Rows.map Grid.ofRows
private theorem box17479_7_gram26_run0_eq : (box17479_7_gram24_right.bind (run row17479Orientation.signs 32 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832843291324251432186a0a690ba60956021303210a29797a5a395a0957095a07592658065a8b44253605284324251b0514321ba60956097507650925021505310)) = box17479_7_gram26_run0 := by decide +kernel

private def box17479_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram26_run0.bind (run row17479Orientation.signs 32 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832))).map Grid.toRows)
private def box17479_7_gram26_run32 : Option (Grid 12) := box17479_7_gram26_run32Rows.map Grid.ofRows
private theorem box17479_7_gram26_run32_eq : (box17479_7_gram26_run0.bind (run row17479Orientation.signs 32 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832)) = box17479_7_gram26_run32 := by decide +kernel

private def box17479_7_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram26_run32.bind (run row17479Orientation.signs 2 0x907697a5))).map Grid.toRows)
private def box17479_7_gram26_run64 : Option (Grid 12) := box17479_7_gram26_run64Rows.map Grid.ofRows
private theorem box17479_7_gram26_run64_eq : (box17479_7_gram26_run32.bind (run row17479Orientation.signs 2 0x907697a5)) = box17479_7_gram26_run64 := by decide +kernel

private theorem box17479_7_gram26_run : box17479_7_gram24_right.bind (run row17479Orientation.signs 66 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832843291324251432186a0a690ba60956021303210a29797a5a395a0957095a07592658065a8b44253605284324251b0514321ba60956097507650925021505310) = box17479_7_gram26_run64 :=
  run_from_eq row17479Orientation.signs 32 34 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832843291324251432186a0a690ba60956021303210a29797a5a395a0957095a07592658065a8b44253605284324251b0514321ba60956097507650925021505310 box17479_7_gram26_run0_eq (run_from_eq row17479Orientation.signs 32 2 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832 box17479_7_gram26_run32_eq (box17479_7_gram26_run64_eq))

def box17479_7_gram26 : Tree 12 := .close 66 0x907697a576a560a5a685a075a5b4b5a4b593ba43b5437592b38292314321a690a560956097503210b9a7b2a797a5ba85a0759075a8659265a8b4b3a4a24376927592a832843291324251432186a0a690ba60956021303210a29797a5a395a0957095a07592658065a8b44253605284324251b0514321ba60956097507650925021505310
private theorem box17479_7_gram26_checked : box17479_7_gram26.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram26_run (by decide +kernel)

def box17479_7_gram24 : Tree 12 := .split 19 0xb6a7ba60b072b68176a96193a690a6506340b685a075a07286514321a2436152425140519150 0 5 (98128291376953) box17479_7_gram25 box17479_7_gram26
private theorem box17479_7_gram24_checked : box17479_7_gram24.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram23_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram24_run box17479_7_gram24_left_eq box17479_7_gram24_right_eq box17479_7_gram25_checked box17479_7_gram26_checked

private def box17479_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram23_right.bind (run row17479Orientation.signs 2 0x31202185))).map Grid.toRows)
private def box17479_7_gram27_run0 : Option (Grid 12) := box17479_7_gram27_run0Rows.map Grid.ofRows
private theorem box17479_7_gram27_run0_eq : (box17479_7_gram23_right.bind (run row17479Orientation.signs 2 0x31202185)) = box17479_7_gram27_run0 := by decide +kernel

private theorem box17479_7_gram27_run : box17479_7_gram23_right.bind (run row17479Orientation.signs 2 0x31202185) = box17479_7_gram27_run0 :=
  box17479_7_gram27_run0_eq

def box17479_7_gram27 : Tree 12 := .close 2 0x31202185
private theorem box17479_7_gram27_checked : box17479_7_gram27.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram27_run (by decide +kernel)

def box17479_7_gram23 : Tree 12 := .split 19 0x43212130a39570954251a3505120321097a5a095956095402130321060524051a04121505310 1 5 (144663884248129) box17479_7_gram24 box17479_7_gram27
private theorem box17479_7_gram23_checked : box17479_7_gram23.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram21_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram23_run box17479_7_gram23_left_eq box17479_7_gram23_right_eq box17479_7_gram24_checked box17479_7_gram27_checked

def box17479_7_gram21 : Tree 12 := .split 3 0x946040515120 0 5 (77026054202709) box17479_7_gram22 box17479_7_gram23
private theorem box17479_7_gram21_checked : box17479_7_gram21.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram21_run box17479_7_gram21_left_eq box17479_7_gram21_right_eq box17479_7_gram22_checked box17479_7_gram23_checked

private theorem box17479_7_gram28_run : box17479_7_gram20_right.bind (run row17479Orientation.signs 0 0x0) = box17479_7_gram20_right :=
  run_from_zero row17479Orientation.signs 0 box17479_7_gram20_right

private def box17479_7_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram20_right 0 0 0 5 (162230248121638) false).map Grid.toRows)
private def box17479_7_gram28_left : Option (Grid 12) := box17479_7_gram28_leftRows.map Grid.ofRows
private theorem box17479_7_gram28_left_eq : splitChild? row17479Orientation.signs box17479_7_gram20_right 0 0 0 5 (162230248121638) false = box17479_7_gram28_left := by decide +kernel

private def box17479_7_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram20_right 0 0 0 5 (162230248121638) true).map Grid.toRows)
private def box17479_7_gram28_right : Option (Grid 12) := box17479_7_gram28_rightRows.map Grid.ofRows
private theorem box17479_7_gram28_right_eq : splitChild? row17479Orientation.signs box17479_7_gram20_right 0 0 0 5 (162230248121638) true = box17479_7_gram28_right := by decide +kernel

private def box17479_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram28_left.bind (run row17479Orientation.signs 2 0x60525310))).map Grid.toRows)
private def box17479_7_gram29_run0 : Option (Grid 12) := box17479_7_gram29_run0Rows.map Grid.ofRows
private theorem box17479_7_gram29_run0_eq : (box17479_7_gram28_left.bind (run row17479Orientation.signs 2 0x60525310)) = box17479_7_gram29_run0 := by decide +kernel

private theorem box17479_7_gram29_run : box17479_7_gram28_left.bind (run row17479Orientation.signs 2 0x60525310) = box17479_7_gram29_run0 :=
  box17479_7_gram29_run0_eq

private def box17479_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram29_run0 0 0 1 5 (151658546398056) false).map Grid.toRows)
private def box17479_7_gram29_left : Option (Grid 12) := box17479_7_gram29_leftRows.map Grid.ofRows
private theorem box17479_7_gram29_left_eq : splitChild? row17479Orientation.signs box17479_7_gram29_run0 0 0 1 5 (151658546398056) false = box17479_7_gram29_left := by decide +kernel

private def box17479_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram29_run0 0 0 1 5 (151658546398056) true).map Grid.toRows)
private def box17479_7_gram29_right : Option (Grid 12) := box17479_7_gram29_rightRows.map Grid.ofRows
private theorem box17479_7_gram29_right_eq : splitChild? row17479Orientation.signs box17479_7_gram29_run0 0 0 1 5 (151658546398056) true = box17479_7_gram29_right := by decide +kernel

private def box17479_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram29_left.bind (run row17479Orientation.signs 5 0x95439460403143214251))).map Grid.toRows)
private def box17479_7_gram30_run0 : Option (Grid 12) := box17479_7_gram30_run0Rows.map Grid.ofRows
private theorem box17479_7_gram30_run0_eq : (box17479_7_gram29_left.bind (run row17479Orientation.signs 5 0x95439460403143214251)) = box17479_7_gram30_run0 := by decide +kernel

private theorem box17479_7_gram30_run : box17479_7_gram29_left.bind (run row17479Orientation.signs 5 0x95439460403143214251) = box17479_7_gram30_run0 :=
  box17479_7_gram30_run0_eq

private def box17479_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram30_run0 0 0 0 5 (140730388336418) false).map Grid.toRows)
private def box17479_7_gram30_left : Option (Grid 12) := box17479_7_gram30_leftRows.map Grid.ofRows
private theorem box17479_7_gram30_left_eq : splitChild? row17479Orientation.signs box17479_7_gram30_run0 0 0 0 5 (140730388336418) false = box17479_7_gram30_left := by decide +kernel

private def box17479_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_7_gram30_run0 0 0 0 5 (140730388336418) true).map Grid.toRows)
private def box17479_7_gram30_right : Option (Grid 12) := box17479_7_gram30_rightRows.map Grid.ofRows
private theorem box17479_7_gram30_right_eq : splitChild? row17479Orientation.signs box17479_7_gram30_run0 0 0 0 5 (140730388336418) true = box17479_7_gram30_right := by decide +kernel

private def box17479_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram30_left.bind (run row17479Orientation.signs 32 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052b681806195609250715063107095b685926561939052865143219560915061507120631097a58795a3956395926580659853a253a05361526052956021505310))).map Grid.toRows)
private def box17479_7_gram31_run0 : Option (Grid 12) := box17479_7_gram31_run0Rows.map Grid.ofRows
private theorem box17479_7_gram31_run0_eq : (box17479_7_gram30_left.bind (run row17479Orientation.signs 32 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052b681806195609250715063107095b685926561939052865143219560915061507120631097a58795a3956395926580659853a253a05361526052956021505310)) = box17479_7_gram31_run0 := by decide +kernel

private def box17479_7_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram31_run0.bind (run row17479Orientation.signs 32 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052))).map Grid.toRows)
private def box17479_7_gram31_run32 : Option (Grid 12) := box17479_7_gram31_run32Rows.map Grid.ofRows
private theorem box17479_7_gram31_run32_eq : (box17479_7_gram31_run0.bind (run row17479Orientation.signs 32 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052)) = box17479_7_gram31_run32 := by decide +kernel

private def box17479_7_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram31_run32.bind (run row17479Orientation.signs 19 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250))).map Grid.toRows)
private def box17479_7_gram31_run64 : Option (Grid 12) := box17479_7_gram31_run64Rows.map Grid.ofRows
private theorem box17479_7_gram31_run64_eq : (box17479_7_gram31_run32.bind (run row17479Orientation.signs 19 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250)) = box17479_7_gram31_run64 := by decide +kernel

private theorem box17479_7_gram31_run : box17479_7_gram30_left.bind (run row17479Orientation.signs 83 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052b681806195609250715063107095b685926561939052865143219560915061507120631097a58795a3956395926580659853a253a05361526052956021505310) = box17479_7_gram31_run64 :=
  run_from_eq row17479Orientation.signs 32 51 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052b681806195609250715063107095b685926561939052865143219560915061507120631097a58795a3956395926580659853a253a05361526052956021505310 box17479_7_gram31_run0_eq (run_from_eq row17479Orientation.signs 32 19 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052 box17479_7_gram31_run32_eq (box17479_7_gram31_run64_eq))

def box17479_7_gram31 : Tree 12 := .close 83 0x92b892a8a298a8b7b9a7b297a287928797a5a29587927592978287b1ba81b981a86095609250715091308130a8b7b9a77095b985a075926582658093a14387927592905287b1ba61a6908690986095609750861097a5a395a095a07592656193a14398529052b681806195609250715063107095b685926561939052865143219560915061507120631097a58795a3956395926580659853a253a05361526052956021505310
private theorem box17479_7_gram31_checked : box17479_7_gram31.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram30_left = true :=
  Tree.checkToFrom_close_eq box17479_7_gram31_run (by decide +kernel)

private def box17479_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram30_right.bind (run row17479Orientation.signs 5 0x95209265956060529530))).map Grid.toRows)
private def box17479_7_gram32_run0 : Option (Grid 12) := box17479_7_gram32_run0Rows.map Grid.ofRows
private theorem box17479_7_gram32_run0_eq : (box17479_7_gram30_right.bind (run row17479Orientation.signs 5 0x95209265956060529530)) = box17479_7_gram32_run0 := by decide +kernel

private theorem box17479_7_gram32_run : box17479_7_gram30_right.bind (run row17479Orientation.signs 5 0x95209265956060529530) = box17479_7_gram32_run0 :=
  box17479_7_gram32_run0_eq

def box17479_7_gram32 : Tree 12 := .close 5 0x95209265956060529530
private theorem box17479_7_gram32_checked : box17479_7_gram32.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram32_run (by decide +kernel)

def box17479_7_gram30 : Tree 12 := .split 5 0x95439460403143214251 0 5 (140730388336418) box17479_7_gram31 box17479_7_gram32
private theorem box17479_7_gram30_checked : box17479_7_gram30.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram29_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram30_run box17479_7_gram30_left_eq box17479_7_gram30_right_eq box17479_7_gram31_checked box17479_7_gram32_checked

private def box17479_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram29_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_7_gram33_run0 : Option (Grid 12) := box17479_7_gram33_run0Rows.map Grid.ofRows
private theorem box17479_7_gram33_run0_eq : (box17479_7_gram29_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_7_gram33_run0 := by decide +kernel

private theorem box17479_7_gram33_run : box17479_7_gram29_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_7_gram33_run0 :=
  box17479_7_gram33_run0_eq

def box17479_7_gram33 : Tree 12 := .close 1 0x2185
private theorem box17479_7_gram33_checked : box17479_7_gram33.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram29_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram33_run (by decide +kernel)

def box17479_7_gram29 : Tree 12 := .split 2 0x60525310 1 5 (151658546398056) box17479_7_gram30 box17479_7_gram33
private theorem box17479_7_gram29_checked : box17479_7_gram29.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram28_left = true :=
  Tree.checkToFrom_split_eq box17479_7_gram29_run box17479_7_gram29_left_eq box17479_7_gram29_right_eq box17479_7_gram30_checked box17479_7_gram33_checked

private def box17479_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_7_gram28_right.bind (run row17479Orientation.signs 12 0x809698658693958398538053635260525031953051305310))).map Grid.toRows)
private def box17479_7_gram34_run0 : Option (Grid 12) := box17479_7_gram34_run0Rows.map Grid.ofRows
private theorem box17479_7_gram34_run0_eq : (box17479_7_gram28_right.bind (run row17479Orientation.signs 12 0x809698658693958398538053635260525031953051305310)) = box17479_7_gram34_run0 := by decide +kernel

private theorem box17479_7_gram34_run : box17479_7_gram28_right.bind (run row17479Orientation.signs 12 0x809698658693958398538053635260525031953051305310) = box17479_7_gram34_run0 :=
  box17479_7_gram34_run0_eq

def box17479_7_gram34 : Tree 12 := .close 12 0x809698658693958398538053635260525031953051305310
private theorem box17479_7_gram34_checked : box17479_7_gram34.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram28_right = true :=
  Tree.checkToFrom_close_eq box17479_7_gram34_run (by decide +kernel)

def box17479_7_gram28 : Tree 12 := .split 0 0x0 0 5 (162230248121638) box17479_7_gram29 box17479_7_gram34
private theorem box17479_7_gram28_checked : box17479_7_gram28.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram28_run box17479_7_gram28_left_eq box17479_7_gram28_right_eq box17479_7_gram29_checked box17479_7_gram34_checked

def box17479_7_gram20 : Tree 12 := .split 9 0x32102130321021303210213032102185b581 0 5 (119230528551198) box17479_7_gram21 box17479_7_gram28
private theorem box17479_7_gram20_checked : box17479_7_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_7_gram20_run box17479_7_gram20_left_eq box17479_7_gram20_right_eq box17479_7_gram21_checked box17479_7_gram28_checked

def box17479_7_gram0 : Tree 12 := .split 4 0x94604031a8755082 1 5 (116139792878994) box17479_7_gram1 box17479_7_gram20
private theorem box17479_7_gram0_checked : box17479_7_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_7_start = true :=
  Tree.checkToFrom_split_eq box17479_7_gram0_run box17479_7_gram0_left_eq box17479_7_gram0_right_eq box17479_7_gram1_checked box17479_7_gram20_checked

def box17479_7 : CoherenceTree 12 := .box box17479_7_gram0

theorem box17479_7_checked : box17479_7.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box17479_7_gram0)
    box17479_7_start_eq box17479_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
