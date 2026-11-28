module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17501Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17501 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17501_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17501Pattern row17501Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box17501_11_start : Option (Grid 12) := box17501_11_startRows.map Grid.ofRows
private theorem box17501_11_start_eq : (some (angleStart row17501Pattern row17501Cuts (207851678114774, 208221114021707))) = box17501_11_start := by decide +kernel

private def box17501_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382))).map Grid.toRows)
private def box17501_11_gram0_run0 : Option (Grid 12) := box17501_11_gram0_run0Rows.map Grid.ofRows
private theorem box17501_11_gram0_run0_eq : (box17501_11_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382)) = box17501_11_gram0_run0 := by decide +kernel

private theorem box17501_11_gram0_run : box17501_11_start.bind (run row17501Orientation.signs 7 0xb2874265438197a5649584b27382) = box17501_11_gram0_run0 :=
  box17501_11_gram0_run0_eq

private def box17501_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram0_run0 0 0 3 6 (-116858542213403) false).map Grid.toRows)
private def box17501_11_gram0_left : Option (Grid 12) := box17501_11_gram0_leftRows.map Grid.ofRows
private theorem box17501_11_gram0_left_eq : splitChild? row17501Orientation.signs box17501_11_gram0_run0 0 0 3 6 (-116858542213403) false = box17501_11_gram0_left := by decide +kernel

private def box17501_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram0_run0 0 0 3 6 (-116858542213403) true).map Grid.toRows)
private def box17501_11_gram0_right : Option (Grid 12) := box17501_11_gram0_rightRows.map Grid.ofRows
private theorem box17501_11_gram0_right_eq : splitChild? row17501Orientation.signs box17501_11_gram0_run0 0 0 3 6 (-116858542213403) true = box17501_11_gram0_right := by decide +kernel

private def box17501_11_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram0_left.bind (run row17501Orientation.signs 1 0x3260))).map Grid.toRows)
private def box17501_11_gram1_run0 : Option (Grid 12) := box17501_11_gram1_run0Rows.map Grid.ofRows
private theorem box17501_11_gram1_run0_eq : (box17501_11_gram0_left.bind (run row17501Orientation.signs 1 0x3260)) = box17501_11_gram1_run0 := by decide +kernel

private theorem box17501_11_gram1_run : box17501_11_gram0_left.bind (run row17501Orientation.signs 1 0x3260) = box17501_11_gram1_run0 :=
  box17501_11_gram1_run0_eq

private def box17501_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram1_run0 0 0 2 3 (78121313418605) false).map Grid.toRows)
private def box17501_11_gram1_left : Option (Grid 12) := box17501_11_gram1_leftRows.map Grid.ofRows
private theorem box17501_11_gram1_left_eq : splitChild? row17501Orientation.signs box17501_11_gram1_run0 0 0 2 3 (78121313418605) false = box17501_11_gram1_left := by decide +kernel

private def box17501_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram1_run0 0 0 2 3 (78121313418605) true).map Grid.toRows)
private def box17501_11_gram1_right : Option (Grid 12) := box17501_11_gram1_rightRows.map Grid.ofRows
private theorem box17501_11_gram1_right_eq : splitChild? row17501Orientation.signs box17501_11_gram1_run0 0 0 2 3 (78121313418605) true = box17501_11_gram1_right := by decide +kernel

private theorem box17501_11_gram2_run : box17501_11_gram1_left.bind (run row17501Orientation.signs 0 0x0) = box17501_11_gram1_left :=
  run_from_zero row17501Orientation.signs 0 box17501_11_gram1_left

private def box17501_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram1_left 0 0 3 6 (-162539828117555) false).map Grid.toRows)
private def box17501_11_gram2_left : Option (Grid 12) := box17501_11_gram2_leftRows.map Grid.ofRows
private theorem box17501_11_gram2_left_eq : splitChild? row17501Orientation.signs box17501_11_gram1_left 0 0 3 6 (-162539828117555) false = box17501_11_gram2_left := by decide +kernel

private def box17501_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram1_left 0 0 3 6 (-162539828117555) true).map Grid.toRows)
private def box17501_11_gram2_right : Option (Grid 12) := box17501_11_gram2_rightRows.map Grid.ofRows
private theorem box17501_11_gram2_right_eq : splitChild? row17501Orientation.signs box17501_11_gram1_left 0 0 3 6 (-162539828117555) true = box17501_11_gram2_right := by decide +kernel

private theorem box17501_11_gram3_run : box17501_11_gram2_left.bind (run row17501Orientation.signs 0 0x0) = box17501_11_gram2_left :=
  run_from_zero row17501Orientation.signs 0 box17501_11_gram2_left

private def box17501_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram2_left 0 0 3 6 (-185380471069631) false).map Grid.toRows)
private def box17501_11_gram3_left : Option (Grid 12) := box17501_11_gram3_leftRows.map Grid.ofRows
private theorem box17501_11_gram3_left_eq : splitChild? row17501Orientation.signs box17501_11_gram2_left 0 0 3 6 (-185380471069631) false = box17501_11_gram3_left := by decide +kernel

private def box17501_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram2_left 0 0 3 6 (-185380471069631) true).map Grid.toRows)
private def box17501_11_gram3_right : Option (Grid 12) := box17501_11_gram3_rightRows.map Grid.ofRows
private theorem box17501_11_gram3_right_eq : splitChild? row17501Orientation.signs box17501_11_gram2_left 0 0 3 6 (-185380471069631) true = box17501_11_gram3_right := by decide +kernel

private def box17501_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram3_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_11_gram4_run0 : Option (Grid 12) := box17501_11_gram4_run0Rows.map Grid.ofRows
private theorem box17501_11_gram4_run0_eq : (box17501_11_gram3_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_11_gram4_run0 := by decide +kernel

private theorem box17501_11_gram4_run : box17501_11_gram3_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_11_gram4_run0 :=
  box17501_11_gram4_run0_eq

def box17501_11_gram4 : Tree 12 := .close 1 0x6130
private theorem box17501_11_gram4_checked : box17501_11_gram4.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram4_run (by decide +kernel)

private def box17501_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram3_right.bind (run row17501Orientation.signs 5 0x91808596908398638063))).map Grid.toRows)
private def box17501_11_gram5_run0 : Option (Grid 12) := box17501_11_gram5_run0Rows.map Grid.ofRows
private theorem box17501_11_gram5_run0_eq : (box17501_11_gram3_right.bind (run row17501Orientation.signs 5 0x91808596908398638063)) = box17501_11_gram5_run0 := by decide +kernel

private theorem box17501_11_gram5_run : box17501_11_gram3_right.bind (run row17501Orientation.signs 5 0x91808596908398638063) = box17501_11_gram5_run0 :=
  box17501_11_gram5_run0_eq

private def box17501_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram5_run0 0 0 2 3 (45443810438459) false).map Grid.toRows)
private def box17501_11_gram5_left : Option (Grid 12) := box17501_11_gram5_leftRows.map Grid.ofRows
private theorem box17501_11_gram5_left_eq : splitChild? row17501Orientation.signs box17501_11_gram5_run0 0 0 2 3 (45443810438459) false = box17501_11_gram5_left := by decide +kernel

private def box17501_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram5_run0 0 0 2 3 (45443810438459) true).map Grid.toRows)
private def box17501_11_gram5_right : Option (Grid 12) := box17501_11_gram5_rightRows.map Grid.ofRows
private theorem box17501_11_gram5_right_eq : splitChild? row17501Orientation.signs box17501_11_gram5_run0 0 0 2 3 (45443810438459) true = box17501_11_gram5_right := by decide +kernel

private def box17501_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram5_left.bind (run row17501Orientation.signs 4 0x8532538653622130))).map Grid.toRows)
private def box17501_11_gram6_run0 : Option (Grid 12) := box17501_11_gram6_run0Rows.map Grid.ofRows
private theorem box17501_11_gram6_run0_eq : (box17501_11_gram5_left.bind (run row17501Orientation.signs 4 0x8532538653622130)) = box17501_11_gram6_run0 := by decide +kernel

private theorem box17501_11_gram6_run : box17501_11_gram5_left.bind (run row17501Orientation.signs 4 0x8532538653622130) = box17501_11_gram6_run0 :=
  box17501_11_gram6_run0_eq

private def box17501_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram6_run0 0 0 3 6 (-173960149593593) false).map Grid.toRows)
private def box17501_11_gram6_left : Option (Grid 12) := box17501_11_gram6_leftRows.map Grid.ofRows
private theorem box17501_11_gram6_left_eq : splitChild? row17501Orientation.signs box17501_11_gram6_run0 0 0 3 6 (-173960149593593) false = box17501_11_gram6_left := by decide +kernel

private def box17501_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram6_run0 0 0 3 6 (-173960149593593) true).map Grid.toRows)
private def box17501_11_gram6_right : Option (Grid 12) := box17501_11_gram6_rightRows.map Grid.ofRows
private theorem box17501_11_gram6_right_eq : splitChild? row17501Orientation.signs box17501_11_gram6_run0 0 0 3 6 (-173960149593593) true = box17501_11_gram6_right := by decide +kernel

private def box17501_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram6_left.bind (run row17501Orientation.signs 1 0x6130))).map Grid.toRows)
private def box17501_11_gram7_run0 : Option (Grid 12) := box17501_11_gram7_run0Rows.map Grid.ofRows
private theorem box17501_11_gram7_run0_eq : (box17501_11_gram6_left.bind (run row17501Orientation.signs 1 0x6130)) = box17501_11_gram7_run0 := by decide +kernel

private theorem box17501_11_gram7_run : box17501_11_gram6_left.bind (run row17501Orientation.signs 1 0x6130) = box17501_11_gram7_run0 :=
  box17501_11_gram7_run0_eq

def box17501_11_gram7 : Tree 12 := .close 1 0x6130
private theorem box17501_11_gram7_checked : box17501_11_gram7.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram7_run (by decide +kernel)

private def box17501_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram6_right.bind (run row17501Orientation.signs 15 0xa39542534321425343214253432195862163856282965386619398639263))).map Grid.toRows)
private def box17501_11_gram8_run0 : Option (Grid 12) := box17501_11_gram8_run0Rows.map Grid.ofRows
private theorem box17501_11_gram8_run0_eq : (box17501_11_gram6_right.bind (run row17501Orientation.signs 15 0xa39542534321425343214253432195862163856282965386619398639263)) = box17501_11_gram8_run0 := by decide +kernel

private theorem box17501_11_gram8_run : box17501_11_gram6_right.bind (run row17501Orientation.signs 15 0xa39542534321425343214253432195862163856282965386619398639263) = box17501_11_gram8_run0 :=
  box17501_11_gram8_run0_eq

private def box17501_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram8_run0 0 0 2 3 (35469890421778) false).map Grid.toRows)
private def box17501_11_gram8_left : Option (Grid 12) := box17501_11_gram8_leftRows.map Grid.ofRows
private theorem box17501_11_gram8_left_eq : splitChild? row17501Orientation.signs box17501_11_gram8_run0 0 0 2 3 (35469890421778) false = box17501_11_gram8_left := by decide +kernel

private def box17501_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram8_run0 0 0 2 3 (35469890421778) true).map Grid.toRows)
private def box17501_11_gram8_right : Option (Grid 12) := box17501_11_gram8_rightRows.map Grid.ofRows
private theorem box17501_11_gram8_right_eq : splitChild? row17501Orientation.signs box17501_11_gram8_run0 0 0 2 3 (35469890421778) true = box17501_11_gram8_right := by decide +kernel

private def box17501_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram8_left.bind (run row17501Orientation.signs 32 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072ba32b2a79586b386a395b3a44253a543a243ba4285327032b68143218296958673a5a395819392639163a2534253a543a2435362853261326032403143212130))).map Grid.toRows)
private def box17501_11_gram9_run0 : Option (Grid 12) := box17501_11_gram9_run0Rows.map Grid.ofRows
private theorem box17501_11_gram9_run0_eq : (box17501_11_gram8_left.bind (run row17501Orientation.signs 32 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072ba32b2a79586b386a395b3a44253a543a243ba4285327032b68143218296958673a5a395819392639163a2534253a543a2435362853261326032403143212130)) = box17501_11_gram9_run0 := by decide +kernel

private def box17501_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram9_run0.bind (run row17501Orientation.signs 19 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072))).map Grid.toRows)
private def box17501_11_gram9_run32 : Option (Grid 12) := box17501_11_gram9_run32Rows.map Grid.ofRows
private theorem box17501_11_gram9_run32_eq : (box17501_11_gram9_run0.bind (run row17501Orientation.signs 19 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072)) = box17501_11_gram9_run32 := by decide +kernel

private theorem box17501_11_gram9_run : box17501_11_gram8_left.bind (run row17501Orientation.signs 51 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072ba32b2a79586b386a395b3a44253a543a243ba4285327032b68143218296958673a5a395819392639163a2534253a543a2435362853261326032403143212130) = box17501_11_gram9_run32 :=
  run_from_eq row17501Orientation.signs 32 19 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072ba32b2a79586b386a395b3a44253a543a243ba4285327032b68143218296958673a5a395819392639163a2534253a543a2435362853261326032403143212130 box17501_11_gram9_run0_eq (box17501_11_gram9_run32_eq)

def box17501_11_gram9 : Tree 12 := .close 51 0xa4b3ba4343b2b382b2a7a395b3a4ba63a543a243b382a690b2a7a395b3a4a543a243a043a072ba32b2a79586b386a395b3a44253a543a243ba4285327032b68143218296958673a5a395819392639163a2534253a543a2435362853261326032403143212130
private theorem box17501_11_gram9_checked : box17501_11_gram9.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram9_run (by decide +kernel)

private def box17501_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram8_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_11_gram10_run0 : Option (Grid 12) := box17501_11_gram10_run0Rows.map Grid.ofRows
private theorem box17501_11_gram10_run0_eq : (box17501_11_gram8_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_11_gram10_run0 := by decide +kernel

private theorem box17501_11_gram10_run : box17501_11_gram8_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_11_gram10_run0 :=
  box17501_11_gram10_run0_eq

def box17501_11_gram10 : Tree 12 := .close 1 0x6032
private theorem box17501_11_gram10_checked : box17501_11_gram10.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram10_run (by decide +kernel)

def box17501_11_gram8 : Tree 12 := .split 15 0xa39542534321425343214253432195862163856282965386619398639263 2 3 (35469890421778) box17501_11_gram9 box17501_11_gram10
private theorem box17501_11_gram8_checked : box17501_11_gram8.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box17501_11_gram8_run box17501_11_gram8_left_eq box17501_11_gram8_right_eq box17501_11_gram9_checked box17501_11_gram10_checked

def box17501_11_gram6 : Tree 12 := .split 4 0x8532538653622130 3 6 (-173960149593593) box17501_11_gram7 box17501_11_gram8
private theorem box17501_11_gram6_checked : box17501_11_gram6.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram6_run box17501_11_gram6_left_eq box17501_11_gram6_right_eq box17501_11_gram7_checked box17501_11_gram8_checked

private def box17501_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram5_right.bind (run row17501Orientation.signs 1 0x6032))).map Grid.toRows)
private def box17501_11_gram11_run0 : Option (Grid 12) := box17501_11_gram11_run0Rows.map Grid.ofRows
private theorem box17501_11_gram11_run0_eq : (box17501_11_gram5_right.bind (run row17501Orientation.signs 1 0x6032)) = box17501_11_gram11_run0 := by decide +kernel

private theorem box17501_11_gram11_run : box17501_11_gram5_right.bind (run row17501Orientation.signs 1 0x6032) = box17501_11_gram11_run0 :=
  box17501_11_gram11_run0_eq

def box17501_11_gram11 : Tree 12 := .close 1 0x6032
private theorem box17501_11_gram11_checked : box17501_11_gram11.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram11_run (by decide +kernel)

def box17501_11_gram5 : Tree 12 := .split 5 0x91808596908398638063 2 3 (45443810438459) box17501_11_gram6 box17501_11_gram11
private theorem box17501_11_gram5_checked : box17501_11_gram5.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box17501_11_gram5_run box17501_11_gram5_left_eq box17501_11_gram5_right_eq box17501_11_gram6_checked box17501_11_gram11_checked

def box17501_11_gram3 : Tree 12 := .split 0 0x0 3 6 (-185380471069631) box17501_11_gram4 box17501_11_gram5
private theorem box17501_11_gram3_checked : box17501_11_gram3.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram3_run box17501_11_gram3_left_eq box17501_11_gram3_right_eq box17501_11_gram4_checked box17501_11_gram5_checked

private theorem box17501_11_gram12_run : box17501_11_gram2_right.bind (run row17501Orientation.signs 0 0x0) = box17501_11_gram2_right :=
  run_from_zero row17501Orientation.signs 0 box17501_11_gram2_right

private def box17501_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram2_right 0 0 2 3 (51808641911851) false).map Grid.toRows)
private def box17501_11_gram12_left : Option (Grid 12) := box17501_11_gram12_leftRows.map Grid.ofRows
private theorem box17501_11_gram12_left_eq : splitChild? row17501Orientation.signs box17501_11_gram2_right 0 0 2 3 (51808641911851) false = box17501_11_gram12_left := by decide +kernel

private def box17501_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram2_right 0 0 2 3 (51808641911851) true).map Grid.toRows)
private def box17501_11_gram12_right : Option (Grid 12) := box17501_11_gram12_rightRows.map Grid.ofRows
private theorem box17501_11_gram12_right_eq : splitChild? row17501Orientation.signs box17501_11_gram2_right 0 0 2 3 (51808641911851) true = box17501_11_gram12_right := by decide +kernel

private def box17501_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram12_left.bind (run row17501Orientation.signs 1 0x8032))).map Grid.toRows)
private def box17501_11_gram13_run0 : Option (Grid 12) := box17501_11_gram13_run0Rows.map Grid.ofRows
private theorem box17501_11_gram13_run0_eq : (box17501_11_gram12_left.bind (run row17501Orientation.signs 1 0x8032)) = box17501_11_gram13_run0 := by decide +kernel

private theorem box17501_11_gram13_run : box17501_11_gram12_left.bind (run row17501Orientation.signs 1 0x8032) = box17501_11_gram13_run0 :=
  box17501_11_gram13_run0_eq

private def box17501_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram13_run0 0 0 3 6 (-139699185165479) false).map Grid.toRows)
private def box17501_11_gram13_left : Option (Grid 12) := box17501_11_gram13_leftRows.map Grid.ofRows
private theorem box17501_11_gram13_left_eq : splitChild? row17501Orientation.signs box17501_11_gram13_run0 0 0 3 6 (-139699185165479) false = box17501_11_gram13_left := by decide +kernel

private def box17501_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram13_run0 0 0 3 6 (-139699185165479) true).map Grid.toRows)
private def box17501_11_gram13_right : Option (Grid 12) := box17501_11_gram13_rightRows.map Grid.ofRows
private theorem box17501_11_gram13_right_eq : splitChild? row17501Orientation.signs box17501_11_gram13_run0 0 0 3 6 (-139699185165479) true = box17501_11_gram13_right := by decide +kernel

private def box17501_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863))).map Grid.toRows)
private def box17501_11_gram14_run0 : Option (Grid 12) := box17501_11_gram14_run0Rows.map Grid.ofRows
private theorem box17501_11_gram14_run0_eq : (box17501_11_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863)) = box17501_11_gram14_run0 := by decide +kernel

private theorem box17501_11_gram14_run : box17501_11_gram13_left.bind (run row17501Orientation.signs 4 0x6193918085969863) = box17501_11_gram14_run0 :=
  box17501_11_gram14_run0_eq

private def box17501_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram14_run0 0 0 2 3 (38652306158474) false).map Grid.toRows)
private def box17501_11_gram14_left : Option (Grid 12) := box17501_11_gram14_leftRows.map Grid.ofRows
private theorem box17501_11_gram14_left_eq : splitChild? row17501Orientation.signs box17501_11_gram14_run0 0 0 2 3 (38652306158474) false = box17501_11_gram14_left := by decide +kernel

private def box17501_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram14_run0 0 0 2 3 (38652306158474) true).map Grid.toRows)
private def box17501_11_gram14_right : Option (Grid 12) := box17501_11_gram14_rightRows.map Grid.ofRows
private theorem box17501_11_gram14_right_eq : splitChild? row17501Orientation.signs box17501_11_gram14_run0 0 0 2 3 (38652306158474) true = box17501_11_gram14_right := by decide +kernel

private def box17501_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram14_left.bind (run row17501Orientation.signs 10 0x8532b68143819180538653628132613280322130))).map Grid.toRows)
private def box17501_11_gram15_run0 : Option (Grid 12) := box17501_11_gram15_run0Rows.map Grid.ofRows
private theorem box17501_11_gram15_run0_eq : (box17501_11_gram14_left.bind (run row17501Orientation.signs 10 0x8532b68143819180538653628132613280322130)) = box17501_11_gram15_run0 := by decide +kernel

private theorem box17501_11_gram15_run : box17501_11_gram14_left.bind (run row17501Orientation.signs 10 0x8532b68143819180538653628132613280322130) = box17501_11_gram15_run0 :=
  box17501_11_gram15_run0_eq

private def box17501_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram15_run0 0 0 3 6 (-151119506641517) false).map Grid.toRows)
private def box17501_11_gram15_left : Option (Grid 12) := box17501_11_gram15_leftRows.map Grid.ofRows
private theorem box17501_11_gram15_left_eq : splitChild? row17501Orientation.signs box17501_11_gram15_run0 0 0 3 6 (-151119506641517) false = box17501_11_gram15_left := by decide +kernel

private def box17501_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram15_run0 0 0 3 6 (-151119506641517) true).map Grid.toRows)
private def box17501_11_gram15_right : Option (Grid 12) := box17501_11_gram15_rightRows.map Grid.ofRows
private theorem box17501_11_gram15_right_eq : splitChild? row17501Orientation.signs box17501_11_gram15_run0 0 0 3 6 (-151119506641517) true = box17501_11_gram15_right := by decide +kernel

private def box17501_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram15_left.bind (run row17501Orientation.signs 26 0xb28782969586a39542538532b9814321425353867395928387b2853243218296b986538681936193809392839863916353626132))).map Grid.toRows)
private def box17501_11_gram16_run0 : Option (Grid 12) := box17501_11_gram16_run0Rows.map Grid.ofRows
private theorem box17501_11_gram16_run0_eq : (box17501_11_gram15_left.bind (run row17501Orientation.signs 26 0xb28782969586a39542538532b9814321425353867395928387b2853243218296b986538681936193809392839863916353626132)) = box17501_11_gram16_run0 := by decide +kernel

private theorem box17501_11_gram16_run : box17501_11_gram15_left.bind (run row17501Orientation.signs 26 0xb28782969586a39542538532b9814321425353867395928387b2853243218296b986538681936193809392839863916353626132) = box17501_11_gram16_run0 :=
  box17501_11_gram16_run0_eq

private def box17501_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram16_run0 0 0 2 3 (32074138281786) false).map Grid.toRows)
private def box17501_11_gram16_left : Option (Grid 12) := box17501_11_gram16_leftRows.map Grid.ofRows
private theorem box17501_11_gram16_left_eq : splitChild? row17501Orientation.signs box17501_11_gram16_run0 0 0 2 3 (32074138281786) false = box17501_11_gram16_left := by decide +kernel

private def box17501_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram16_run0 0 0 2 3 (32074138281786) true).map Grid.toRows)
private def box17501_11_gram16_right : Option (Grid 12) := box17501_11_gram16_rightRows.map Grid.ofRows
private theorem box17501_11_gram16_right_eq : splitChild? row17501Orientation.signs box17501_11_gram16_run0 0 0 2 3 (32074138281786) true = box17501_11_gram16_right := by decide +kernel

private def box17501_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram16_left.bind (run row17501Orientation.signs 32 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653a253a243a072ba4275327132a0329586a3957395a253a2437382853287b1b681b281872171209586a39590834253536285328132713261327032603243212130))).map Grid.toRows)
private def box17501_11_gram17_run0 : Option (Grid 12) := box17501_11_gram17_run0Rows.map Grid.ofRows
private theorem box17501_11_gram17_run0_eq : (box17501_11_gram16_left.bind (run row17501Orientation.signs 32 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653a253a243a072ba4275327132a0329586a3957395a253a2437382853287b1b681b281872171209586a39590834253536285328132713261327032603243212130)) = box17501_11_gram17_run0 := by decide +kernel

private def box17501_11_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram17_run0.bind (run row17501Orientation.signs 32 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653))).map Grid.toRows)
private def box17501_11_gram17_run32 : Option (Grid 12) := box17501_11_gram17_run32Rows.map Grid.ofRows
private theorem box17501_11_gram17_run32_eq : (box17501_11_gram17_run0.bind (run row17501Orientation.signs 32 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653)) = box17501_11_gram17_run32 := by decide +kernel

private def box17501_11_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram17_run32.bind (run row17501Orientation.signs 6 0xb27474b342b3b24343b2b382))).map Grid.toRows)
private def box17501_11_gram17_run64 : Option (Grid 12) := box17501_11_gram17_run64Rows.map Grid.ofRows
private theorem box17501_11_gram17_run64_eq : (box17501_11_gram17_run32.bind (run row17501Orientation.signs 6 0xb27474b342b3b24343b2b382)) = box17501_11_gram17_run64 := by decide +kernel

private theorem box17501_11_gram17_run : box17501_11_gram16_left.bind (run row17501Orientation.signs 70 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653a253a243a072ba4275327132a0329586a3957395a253a2437382853287b1b681b281872171209586a39590834253536285328132713261327032603243212130) = box17501_11_gram17_run64 :=
  run_from_eq row17501Orientation.signs 32 38 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653a253a243a072ba4275327132a0329586a3957395a253a2437382853287b1b681b281872171209586a39590834253536285328132713261327032603243212130 box17501_11_gram17_run0_eq (run_from_eq row17501Orientation.signs 32 6 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653 box17501_11_gram17_run32_eq (box17501_11_gram17_run64_eq))

def box17501_11_gram17 : Tree 12 := .close 70 0xb27474b342b3b24343b2b3827382b34287b1b2a77395ba63b243a243b382a672b342753274327132a690b2a797a5a395ba63a543a243b3827382a672a072b34287b176b1a690b2a7a395a653a253a243a072ba4275327132a0329586a3957395a253a2437382853287b1b681b281872171209586a39590834253536285328132713261327032603243212130
private theorem box17501_11_gram17_checked : box17501_11_gram17.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram17_run (by decide +kernel)

private def box17501_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram16_right.bind (run row17501Orientation.signs 26 0xb972976276b1b981b681b281826192317120b29797a5819392839163a543b97295625362713261327032b2819231432182302130))).map Grid.toRows)
private def box17501_11_gram18_run0 : Option (Grid 12) := box17501_11_gram18_run0Rows.map Grid.ofRows
private theorem box17501_11_gram18_run0_eq : (box17501_11_gram16_right.bind (run row17501Orientation.signs 26 0xb972976276b1b981b681b281826192317120b29797a5819392839163a543b97295625362713261327032b2819231432182302130)) = box17501_11_gram18_run0 := by decide +kernel

private theorem box17501_11_gram18_run : box17501_11_gram16_right.bind (run row17501Orientation.signs 26 0xb972976276b1b981b681b281826192317120b29797a5819392839163a543b97295625362713261327032b2819231432182302130) = box17501_11_gram18_run0 :=
  box17501_11_gram18_run0_eq

def box17501_11_gram18 : Tree 12 := .close 26 0xb972976276b1b981b681b281826192317120b29797a5819392839163a543b97295625362713261327032b2819231432182302130
private theorem box17501_11_gram18_checked : box17501_11_gram18.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram18_run (by decide +kernel)

def box17501_11_gram16 : Tree 12 := .split 26 0xb28782969586a39542538532b9814321425353867395928387b2853243218296b986538681936193809392839863916353626132 2 3 (32074138281786) box17501_11_gram17 box17501_11_gram18
private theorem box17501_11_gram16_checked : box17501_11_gram16.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram16_run box17501_11_gram16_left_eq box17501_11_gram16_right_eq box17501_11_gram17_checked box17501_11_gram18_checked

private def box17501_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram15_right.bind (run row17501Orientation.signs 21 0xb382b2a7ba42a24387b273a5a395b2819586425385328132432182969283986392639253425353624321))).map Grid.toRows)
private def box17501_11_gram19_run0 : Option (Grid 12) := box17501_11_gram19_run0Rows.map Grid.ofRows
private theorem box17501_11_gram19_run0_eq : (box17501_11_gram15_right.bind (run row17501Orientation.signs 21 0xb382b2a7ba42a24387b273a5a395b2819586425385328132432182969283986392639253425353624321)) = box17501_11_gram19_run0 := by decide +kernel

private theorem box17501_11_gram19_run : box17501_11_gram15_right.bind (run row17501Orientation.signs 21 0xb382b2a7ba42a24387b273a5a395b2819586425385328132432182969283986392639253425353624321) = box17501_11_gram19_run0 :=
  box17501_11_gram19_run0_eq

private def box17501_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram19_run0 0 0 2 3 (32074138281786) false).map Grid.toRows)
private def box17501_11_gram19_left : Option (Grid 12) := box17501_11_gram19_leftRows.map Grid.ofRows
private theorem box17501_11_gram19_left_eq : splitChild? row17501Orientation.signs box17501_11_gram19_run0 0 0 2 3 (32074138281786) false = box17501_11_gram19_left := by decide +kernel

private def box17501_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram19_run0 0 0 2 3 (32074138281786) true).map Grid.toRows)
private def box17501_11_gram19_right : Option (Grid 12) := box17501_11_gram19_rightRows.map Grid.ofRows
private theorem box17501_11_gram19_right_eq : splitChild? row17501Orientation.signs box17501_11_gram19_run0 0 0 2 3 (32074138281786) true = box17501_11_gram19_right := by decide +kernel

private def box17501_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram19_left.bind (run row17501Orientation.signs 19 0x82b4b273b3827382843287b17120b2a7829673a5a39592634253a24353628132713270322130))).map Grid.toRows)
private def box17501_11_gram20_run0 : Option (Grid 12) := box17501_11_gram20_run0Rows.map Grid.ofRows
private theorem box17501_11_gram20_run0_eq : (box17501_11_gram19_left.bind (run row17501Orientation.signs 19 0x82b4b273b3827382843287b17120b2a7829673a5a39592634253a24353628132713270322130)) = box17501_11_gram20_run0 := by decide +kernel

private theorem box17501_11_gram20_run : box17501_11_gram19_left.bind (run row17501Orientation.signs 19 0x82b4b273b3827382843287b17120b2a7829673a5a39592634253a24353628132713270322130) = box17501_11_gram20_run0 :=
  box17501_11_gram20_run0_eq

def box17501_11_gram20 : Tree 12 := .close 19 0x82b4b273b3827382843287b17120b2a7829673a5a39592634253a24353628132713270322130
private theorem box17501_11_gram20_checked : box17501_11_gram20.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram20_run (by decide +kernel)

private def box17501_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram19_right.bind (run row17501Orientation.signs 20 0x21b8b2a78296ba958193b9839163b543a543a243ba72b9725362b5326132b2819231b32143212130))).map Grid.toRows)
private def box17501_11_gram21_run0 : Option (Grid 12) := box17501_11_gram21_run0Rows.map Grid.ofRows
private theorem box17501_11_gram21_run0_eq : (box17501_11_gram19_right.bind (run row17501Orientation.signs 20 0x21b8b2a78296ba958193b9839163b543a543a243ba72b9725362b5326132b2819231b32143212130)) = box17501_11_gram21_run0 := by decide +kernel

private theorem box17501_11_gram21_run : box17501_11_gram19_right.bind (run row17501Orientation.signs 20 0x21b8b2a78296ba958193b9839163b543a543a243ba72b9725362b5326132b2819231b32143212130) = box17501_11_gram21_run0 :=
  box17501_11_gram21_run0_eq

def box17501_11_gram21 : Tree 12 := .close 20 0x21b8b2a78296ba958193b9839163b543a543a243ba72b9725362b5326132b2819231b32143212130
private theorem box17501_11_gram21_checked : box17501_11_gram21.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram21_run (by decide +kernel)

def box17501_11_gram19 : Tree 12 := .split 21 0xb382b2a7ba42a24387b273a5a395b2819586425385328132432182969283986392639253425353624321 2 3 (32074138281786) box17501_11_gram20 box17501_11_gram21
private theorem box17501_11_gram19_checked : box17501_11_gram19.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box17501_11_gram19_run box17501_11_gram19_left_eq box17501_11_gram19_right_eq box17501_11_gram20_checked box17501_11_gram21_checked

def box17501_11_gram15 : Tree 12 := .split 10 0x8532b68143819180538653628132613280322130 3 6 (-151119506641517) box17501_11_gram16 box17501_11_gram19
private theorem box17501_11_gram15_checked : box17501_11_gram15.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram15_run box17501_11_gram15_left_eq box17501_11_gram15_right_eq box17501_11_gram16_checked box17501_11_gram19_checked

private def box17501_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram14_right.bind (run row17501Orientation.signs 32 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b5628432532143214230b297b28797a5a39587b2b97295625162ba42b981b681b28182619231403153214321421081936193b983928391635362516261324031b321432140212130))).map Grid.toRows)
private def box17501_11_gram22_run0 : Option (Grid 12) := box17501_11_gram22_run0Rows.map Grid.ofRows
private theorem box17501_11_gram22_run0_eq : (box17501_11_gram14_right.bind (run row17501Orientation.signs 32 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b5628432532143214230b297b28797a5a39587b2b97295625162ba42b981b681b28182619231403153214321421081936193b983928391635362516261324031b321432140212130)) = box17501_11_gram22_run0 := by decide +kernel

private def box17501_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram22_run0.bind (run row17501Orientation.signs 17 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b562843253214321))).map Grid.toRows)
private def box17501_11_gram22_run32 : Option (Grid 12) := box17501_11_gram22_run32Rows.map Grid.ofRows
private theorem box17501_11_gram22_run32_eq : (box17501_11_gram22_run0.bind (run row17501Orientation.signs 17 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b562843253214321)) = box17501_11_gram22_run32 := by decide +kernel

private theorem box17501_11_gram22_run : box17501_11_gram14_right.bind (run row17501Orientation.signs 49 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b5628432532143214230b297b28797a5a39587b2b97295625162ba42b981b681b28182619231403153214321421081936193b983928391635362516261324031b321432140212130) = box17501_11_gram22_run32 :=
  run_from_eq row17501Orientation.signs 32 17 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b5628432532143214230b297b28797a5a39587b2b97295625162ba42b981b681b28182619231403153214321421081936193b983928391635362516261324031b321432140212130 box17501_11_gram22_run0_eq (box17501_11_gram22_run32_eq)

def box17501_11_gram22 : Tree 12 := .close 49 0xa8b2ba92a892b982ba7282b1a2b7b2a7ba95a8b4a543a243b972b5628432532143214230b297b28797a5a39587b2b97295625162ba42b981b681b28182619231403153214321421081936193b983928391635362516261324031b321432140212130
private theorem box17501_11_gram22_checked : box17501_11_gram22.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram22_run (by decide +kernel)

def box17501_11_gram14 : Tree 12 := .split 4 0x6193918085969863 2 3 (38652306158474) box17501_11_gram15 box17501_11_gram22
private theorem box17501_11_gram14_checked : box17501_11_gram14.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram14_run box17501_11_gram14_left_eq box17501_11_gram14_right_eq box17501_11_gram15_checked box17501_11_gram22_checked

private def box17501_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram13_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863))).map Grid.toRows)
private def box17501_11_gram23_run0 : Option (Grid 12) := box17501_11_gram23_run0Rows.map Grid.ofRows
private theorem box17501_11_gram23_run0_eq : (box17501_11_gram13_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863)) = box17501_11_gram23_run0 := by decide +kernel

private theorem box17501_11_gram23_run : box17501_11_gram13_right.bind (run row17501Orientation.signs 6 0x538661939180859692839863) = box17501_11_gram23_run0 :=
  box17501_11_gram23_run0_eq

private def box17501_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram23_run0 0 0 2 3 (38652306158474) false).map Grid.toRows)
private def box17501_11_gram23_left : Option (Grid 12) := box17501_11_gram23_leftRows.map Grid.ofRows
private theorem box17501_11_gram23_left_eq : splitChild? row17501Orientation.signs box17501_11_gram23_run0 0 0 2 3 (38652306158474) false = box17501_11_gram23_left := by decide +kernel

private def box17501_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram23_run0 0 0 2 3 (38652306158474) true).map Grid.toRows)
private def box17501_11_gram23_right : Option (Grid 12) := box17501_11_gram23_rightRows.map Grid.ofRows
private theorem box17501_11_gram23_right_eq : splitChild? row17501Orientation.signs box17501_11_gram23_run0 0 0 2 3 (38652306158474) true = box17501_11_gram23_right := by decide +kernel

private def box17501_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram23_left.bind (run row17501Orientation.signs 15 0xb3824321b287425387b2b281432181328032438182969263536281322130))).map Grid.toRows)
private def box17501_11_gram24_run0 : Option (Grid 12) := box17501_11_gram24_run0Rows.map Grid.ofRows
private theorem box17501_11_gram24_run0_eq : (box17501_11_gram23_left.bind (run row17501Orientation.signs 15 0xb3824321b287425387b2b281432181328032438182969263536281322130)) = box17501_11_gram24_run0 := by decide +kernel

private theorem box17501_11_gram24_run : box17501_11_gram23_left.bind (run row17501Orientation.signs 15 0xb3824321b287425387b2b281432181328032438182969263536281322130) = box17501_11_gram24_run0 :=
  box17501_11_gram24_run0_eq

private def box17501_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram24_run0 0 0 3 6 (-128278863689441) false).map Grid.toRows)
private def box17501_11_gram24_left : Option (Grid 12) := box17501_11_gram24_leftRows.map Grid.ofRows
private theorem box17501_11_gram24_left_eq : splitChild? row17501Orientation.signs box17501_11_gram24_run0 0 0 3 6 (-128278863689441) false = box17501_11_gram24_left := by decide +kernel

private def box17501_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram24_run0 0 0 3 6 (-128278863689441) true).map Grid.toRows)
private def box17501_11_gram24_right : Option (Grid 12) := box17501_11_gram24_rightRows.map Grid.ofRows
private theorem box17501_11_gram24_right_eq : splitChild? row17501Orientation.signs box17501_11_gram24_run0 0 0 3 6 (-128278863689441) true = box17501_11_gram24_right := by decide +kernel

private def box17501_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram24_left.bind (run row17501Orientation.signs 32 0x5342432142b8b2a78296ba95b584b9839283a243b382b97295628432b281b2a7829697a5ba95a395b5849283a243b9729562853284328132b981b28191808296a395b983928390839863926342535362))).map Grid.toRows)
private def box17501_11_gram25_run0 : Option (Grid 12) := box17501_11_gram25_run0Rows.map Grid.ofRows
private theorem box17501_11_gram25_run0_eq : (box17501_11_gram24_left.bind (run row17501Orientation.signs 32 0x5342432142b8b2a78296ba95b584b9839283a243b382b97295628432b281b2a7829697a5ba95a395b5849283a243b9729562853284328132b981b28191808296a395b983928390839863926342535362)) = box17501_11_gram25_run0 := by decide +kernel

private def box17501_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram25_run0.bind (run row17501Orientation.signs 8 0x5342432142b8b2a78296ba95b584b983))).map Grid.toRows)
private def box17501_11_gram25_run32 : Option (Grid 12) := box17501_11_gram25_run32Rows.map Grid.ofRows
private theorem box17501_11_gram25_run32_eq : (box17501_11_gram25_run0.bind (run row17501Orientation.signs 8 0x5342432142b8b2a78296ba95b584b983)) = box17501_11_gram25_run32 := by decide +kernel

private theorem box17501_11_gram25_run : box17501_11_gram24_left.bind (run row17501Orientation.signs 40 0x5342432142b8b2a78296ba95b584b9839283a243b382b97295628432b281b2a7829697a5ba95a395b5849283a243b9729562853284328132b981b28191808296a395b983928390839863926342535362) = box17501_11_gram25_run32 :=
  run_from_eq row17501Orientation.signs 32 8 0x5342432142b8b2a78296ba95b584b9839283a243b382b97295628432b281b2a7829697a5ba95a395b5849283a243b9729562853284328132b981b28191808296a395b983928390839863926342535362 box17501_11_gram25_run0_eq (box17501_11_gram25_run32_eq)

def box17501_11_gram25 : Tree 12 := .close 40 0x5342432142b8b2a78296ba95b584b9839283a243b382b97295628432b281b2a7829697a5ba95a395b5849283a243b9729562853284328132b981b28191808296a395b983928390839863926342535362
private theorem box17501_11_gram25_checked : box17501_11_gram25.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram25_run (by decide +kernel)

private def box17501_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram24_right.bind (run row17501Orientation.signs 32 0xb273b24373b2b3827382b34287b1b2817120b2a7829673a5ba95a395a2954265b584b9839283a25387b2b382b97295626452853284326432813271327032b2818296a395739592839863926342535362))).map Grid.toRows)
private def box17501_11_gram26_run0 : Option (Grid 12) := box17501_11_gram26_run0Rows.map Grid.ofRows
private theorem box17501_11_gram26_run0_eq : (box17501_11_gram24_right.bind (run row17501Orientation.signs 32 0xb273b24373b2b3827382b34287b1b2817120b2a7829673a5ba95a395a2954265b584b9839283a25387b2b382b97295626452853284326432813271327032b2818296a395739592839863926342535362)) = box17501_11_gram26_run0 := by decide +kernel

private def box17501_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram26_run0.bind (run row17501Orientation.signs 8 0xb273b24373b2b3827382b34287b1b281))).map Grid.toRows)
private def box17501_11_gram26_run32 : Option (Grid 12) := box17501_11_gram26_run32Rows.map Grid.ofRows
private theorem box17501_11_gram26_run32_eq : (box17501_11_gram26_run0.bind (run row17501Orientation.signs 8 0xb273b24373b2b3827382b34287b1b281)) = box17501_11_gram26_run32 := by decide +kernel

private theorem box17501_11_gram26_run : box17501_11_gram24_right.bind (run row17501Orientation.signs 40 0xb273b24373b2b3827382b34287b1b2817120b2a7829673a5ba95a395a2954265b584b9839283a25387b2b382b97295626452853284326432813271327032b2818296a395739592839863926342535362) = box17501_11_gram26_run32 :=
  run_from_eq row17501Orientation.signs 32 8 0xb273b24373b2b3827382b34287b1b2817120b2a7829673a5ba95a395a2954265b584b9839283a25387b2b382b97295626452853284326432813271327032b2818296a395739592839863926342535362 box17501_11_gram26_run0_eq (box17501_11_gram26_run32_eq)

def box17501_11_gram26 : Tree 12 := .close 40 0xb273b24373b2b3827382b34287b1b2817120b2a7829673a5ba95a395a2954265b584b9839283a25387b2b382b97295626452853284326432813271327032b2818296a395739592839863926342535362
private theorem box17501_11_gram26_checked : box17501_11_gram26.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram26_run (by decide +kernel)

def box17501_11_gram24 : Tree 12 := .split 15 0xb3824321b287425387b2b281432181328032438182969263536281322130 3 6 (-128278863689441) box17501_11_gram25 box17501_11_gram26
private theorem box17501_11_gram24_checked : box17501_11_gram24.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram24_run box17501_11_gram24_left_eq box17501_11_gram24_right_eq box17501_11_gram25_checked box17501_11_gram26_checked

private def box17501_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram23_right.bind (run row17501Orientation.signs 32 0xa342a321a2b7a3954253a143ba42a24143219586a3954253a143853243215320a39542535362b28182615321432150215320612081936193916391825162613242b1b28150212130))).map Grid.toRows)
private def box17501_11_gram27_run0 : Option (Grid 12) := box17501_11_gram27_run0Rows.map Grid.ofRows
private theorem box17501_11_gram27_run0_eq : (box17501_11_gram23_right.bind (run row17501Orientation.signs 32 0xa342a321a2b7a3954253a143ba42a24143219586a3954253a143853243215320a39542535362b28182615321432150215320612081936193916391825162613242b1b28150212130)) = box17501_11_gram27_run0 := by decide +kernel

private def box17501_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram27_run0.bind (run row17501Orientation.signs 4 0xa342a321a2b7a395))).map Grid.toRows)
private def box17501_11_gram27_run32 : Option (Grid 12) := box17501_11_gram27_run32Rows.map Grid.ofRows
private theorem box17501_11_gram27_run32_eq : (box17501_11_gram27_run0.bind (run row17501Orientation.signs 4 0xa342a321a2b7a395)) = box17501_11_gram27_run32 := by decide +kernel

private theorem box17501_11_gram27_run : box17501_11_gram23_right.bind (run row17501Orientation.signs 36 0xa342a321a2b7a3954253a143ba42a24143219586a3954253a143853243215320a39542535362b28182615321432150215320612081936193916391825162613242b1b28150212130) = box17501_11_gram27_run32 :=
  run_from_eq row17501Orientation.signs 32 4 0xa342a321a2b7a3954253a143ba42a24143219586a3954253a143853243215320a39542535362b28182615321432150215320612081936193916391825162613242b1b28150212130 box17501_11_gram27_run0_eq (box17501_11_gram27_run32_eq)

def box17501_11_gram27 : Tree 12 := .close 36 0xa342a321a2b7a3954253a143ba42a24143219586a3954253a143853243215320a39542535362b28182615321432150215320612081936193916391825162613242b1b28150212130
private theorem box17501_11_gram27_checked : box17501_11_gram27.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram23_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram27_run (by decide +kernel)

def box17501_11_gram23 : Tree 12 := .split 6 0x538661939180859692839863 2 3 (38652306158474) box17501_11_gram24 box17501_11_gram27
private theorem box17501_11_gram23_checked : box17501_11_gram23.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box17501_11_gram23_run box17501_11_gram23_left_eq box17501_11_gram23_right_eq box17501_11_gram24_checked box17501_11_gram27_checked

def box17501_11_gram13 : Tree 12 := .split 1 0x8032 3 6 (-139699185165479) box17501_11_gram14 box17501_11_gram23
private theorem box17501_11_gram13_checked : box17501_11_gram13.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram13_run box17501_11_gram13_left_eq box17501_11_gram13_right_eq box17501_11_gram14_checked box17501_11_gram23_checked

private def box17501_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130))).map Grid.toRows)
private def box17501_11_gram28_run0 : Option (Grid 12) := box17501_11_gram28_run0Rows.map Grid.ofRows
private theorem box17501_11_gram28_run0_eq : (box17501_11_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130)) = box17501_11_gram28_run0 := by decide +kernel

private theorem box17501_11_gram28_run : box17501_11_gram12_right.bind (run row17501Orientation.signs 6 0x304140212130324143212130) = box17501_11_gram28_run0 :=
  box17501_11_gram28_run0_eq

def box17501_11_gram28 : Tree 12 := .close 6 0x304140212130324143212130
private theorem box17501_11_gram28_checked : box17501_11_gram28.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram28_run (by decide +kernel)

def box17501_11_gram12 : Tree 12 := .split 0 0x0 2 3 (51808641911851) box17501_11_gram13 box17501_11_gram28
private theorem box17501_11_gram12_checked : box17501_11_gram12.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box17501_11_gram12_run box17501_11_gram12_left_eq box17501_11_gram12_right_eq box17501_11_gram13_checked box17501_11_gram28_checked

def box17501_11_gram2 : Tree 12 := .split 0 0x0 3 6 (-162539828117555) box17501_11_gram3 box17501_11_gram12
private theorem box17501_11_gram2_checked : box17501_11_gram2.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram2_run box17501_11_gram2_left_eq box17501_11_gram2_right_eq box17501_11_gram3_checked box17501_11_gram12_checked

private def box17501_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_11_gram29_run0 : Option (Grid 12) := box17501_11_gram29_run0Rows.map Grid.ofRows
private theorem box17501_11_gram29_run0_eq : (box17501_11_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_11_gram29_run0 := by decide +kernel

private theorem box17501_11_gram29_run : box17501_11_gram1_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_11_gram29_run0 :=
  box17501_11_gram29_run0_eq

def box17501_11_gram29 : Tree 12 := .close 3 0x324143212130
private theorem box17501_11_gram29_checked : box17501_11_gram29.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram29_run (by decide +kernel)

def box17501_11_gram1 : Tree 12 := .split 1 0x3260 2 3 (78121313418605) box17501_11_gram2 box17501_11_gram29
private theorem box17501_11_gram1_checked : box17501_11_gram1.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram1_run box17501_11_gram1_left_eq box17501_11_gram1_right_eq box17501_11_gram2_checked box17501_11_gram29_checked

private def box17501_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram0_right.bind (run row17501Orientation.signs 2 0x32805396))).map Grid.toRows)
private def box17501_11_gram30_run0 : Option (Grid 12) := box17501_11_gram30_run0Rows.map Grid.ofRows
private theorem box17501_11_gram30_run0_eq : (box17501_11_gram0_right.bind (run row17501Orientation.signs 2 0x32805396)) = box17501_11_gram30_run0 := by decide +kernel

private theorem box17501_11_gram30_run : box17501_11_gram0_right.bind (run row17501Orientation.signs 2 0x32805396) = box17501_11_gram30_run0 :=
  box17501_11_gram30_run0_eq

private def box17501_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram30_run0 0 0 2 3 (84187746425794) false).map Grid.toRows)
private def box17501_11_gram30_left : Option (Grid 12) := box17501_11_gram30_leftRows.map Grid.ofRows
private theorem box17501_11_gram30_left_eq : splitChild? row17501Orientation.signs box17501_11_gram30_run0 0 0 2 3 (84187746425794) false = box17501_11_gram30_left := by decide +kernel

private def box17501_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram30_run0 0 0 2 3 (84187746425794) true).map Grid.toRows)
private def box17501_11_gram30_right : Option (Grid 12) := box17501_11_gram30_rightRows.map Grid.ofRows
private theorem box17501_11_gram30_right_eq : splitChild? row17501Orientation.signs box17501_11_gram30_run0 0 0 2 3 (84187746425794) true = box17501_11_gram30_right := by decide +kernel

private def box17501_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram30_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_11_gram31_run0 : Option (Grid 12) := box17501_11_gram31_run0Rows.map Grid.ofRows
private theorem box17501_11_gram31_run0_eq : (box17501_11_gram30_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_11_gram31_run0 := by decide +kernel

private theorem box17501_11_gram31_run : box17501_11_gram30_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_11_gram31_run0 :=
  box17501_11_gram31_run0_eq

private def box17501_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram31_run0 0 0 3 6 (-71177256309251) false).map Grid.toRows)
private def box17501_11_gram31_left : Option (Grid 12) := box17501_11_gram31_leftRows.map Grid.ofRows
private theorem box17501_11_gram31_left_eq : splitChild? row17501Orientation.signs box17501_11_gram31_run0 0 0 3 6 (-71177256309251) false = box17501_11_gram31_left := by decide +kernel

private def box17501_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram31_run0 0 0 3 6 (-71177256309251) true).map Grid.toRows)
private def box17501_11_gram31_right : Option (Grid 12) := box17501_11_gram31_rightRows.map Grid.ofRows
private theorem box17501_11_gram31_right_eq : splitChild? row17501Orientation.signs box17501_11_gram31_run0 0 0 3 6 (-71177256309251) true = box17501_11_gram31_right := by decide +kernel

private theorem box17501_11_gram32_run : box17501_11_gram31_left.bind (run row17501Orientation.signs 0 0x0) = box17501_11_gram31_left :=
  run_from_zero row17501Orientation.signs 0 box17501_11_gram31_left

private def box17501_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram31_left 0 0 2 3 (54841858415446) false).map Grid.toRows)
private def box17501_11_gram32_left : Option (Grid 12) := box17501_11_gram32_leftRows.map Grid.ofRows
private theorem box17501_11_gram32_left_eq : splitChild? row17501Orientation.signs box17501_11_gram31_left 0 0 2 3 (54841858415446) false = box17501_11_gram32_left := by decide +kernel

private def box17501_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram31_left 0 0 2 3 (54841858415446) true).map Grid.toRows)
private def box17501_11_gram32_right : Option (Grid 12) := box17501_11_gram32_rightRows.map Grid.ofRows
private theorem box17501_11_gram32_right_eq : splitChild? row17501Orientation.signs box17501_11_gram31_left 0 0 2 3 (54841858415446) true = box17501_11_gram32_right := by decide +kernel

private def box17501_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram32_left.bind (run row17501Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17501_11_gram33_run0 : Option (Grid 12) := box17501_11_gram33_run0Rows.map Grid.ofRows
private theorem box17501_11_gram33_run0_eq : (box17501_11_gram32_left.bind (run row17501Orientation.signs 1 0x2130)) = box17501_11_gram33_run0 := by decide +kernel

private theorem box17501_11_gram33_run : box17501_11_gram32_left.bind (run row17501Orientation.signs 1 0x2130) = box17501_11_gram33_run0 :=
  box17501_11_gram33_run0_eq

private def box17501_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram33_run0 0 0 3 6 (-94017899261327) false).map Grid.toRows)
private def box17501_11_gram33_left : Option (Grid 12) := box17501_11_gram33_leftRows.map Grid.ofRows
private theorem box17501_11_gram33_left_eq : splitChild? row17501Orientation.signs box17501_11_gram33_run0 0 0 3 6 (-94017899261327) false = box17501_11_gram33_left := by decide +kernel

private def box17501_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram33_run0 0 0 3 6 (-94017899261327) true).map Grid.toRows)
private def box17501_11_gram33_right : Option (Grid 12) := box17501_11_gram33_rightRows.map Grid.ofRows
private theorem box17501_11_gram33_right_eq : splitChild? row17501Orientation.signs box17501_11_gram33_run0 0 0 3 6 (-94017899261327) true = box17501_11_gram33_right := by decide +kernel

private def box17501_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram33_left.bind (run row17501Orientation.signs 7 0x8296619391809283803280969863))).map Grid.toRows)
private def box17501_11_gram34_run0 : Option (Grid 12) := box17501_11_gram34_run0Rows.map Grid.ofRows
private theorem box17501_11_gram34_run0_eq : (box17501_11_gram33_left.bind (run row17501Orientation.signs 7 0x8296619391809283803280969863)) = box17501_11_gram34_run0 := by decide +kernel

private theorem box17501_11_gram34_run : box17501_11_gram33_left.bind (run row17501Orientation.signs 7 0x8296619391809283803280969863) = box17501_11_gram34_run0 :=
  box17501_11_gram34_run0_eq

private def box17501_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram34_run0 0 0 2 3 (40168914410272) false).map Grid.toRows)
private def box17501_11_gram34_left : Option (Grid 12) := box17501_11_gram34_leftRows.map Grid.ofRows
private theorem box17501_11_gram34_left_eq : splitChild? row17501Orientation.signs box17501_11_gram34_run0 0 0 2 3 (40168914410272) false = box17501_11_gram34_left := by decide +kernel

private def box17501_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17501Orientation.signs box17501_11_gram34_run0 0 0 2 3 (40168914410272) true).map Grid.toRows)
private def box17501_11_gram34_right : Option (Grid 12) := box17501_11_gram34_rightRows.map Grid.ofRows
private theorem box17501_11_gram34_right_eq : splitChild? row17501Orientation.signs box17501_11_gram34_run0 0 0 2 3 (40168914410272) true = box17501_11_gram34_right := by decide +kernel

private def box17501_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram34_left.bind (run row17501Orientation.signs 32 0x2165516461546143214343626452643242656452643243212160613042536052613250314321619342535132503242b14381b2819180829692835362516261528132803221305320))).map Grid.toRows)
private def box17501_11_gram35_run0 : Option (Grid 12) := box17501_11_gram35_run0Rows.map Grid.ofRows
private theorem box17501_11_gram35_run0_eq : (box17501_11_gram34_left.bind (run row17501Orientation.signs 32 0x2165516461546143214343626452643242656452643243212160613042536052613250314321619342535132503242b14381b2819180829692835362516261528132803221305320)) = box17501_11_gram35_run0 := by decide +kernel

private def box17501_11_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram35_run0.bind (run row17501Orientation.signs 4 0x2165516461546143))).map Grid.toRows)
private def box17501_11_gram35_run32 : Option (Grid 12) := box17501_11_gram35_run32Rows.map Grid.ofRows
private theorem box17501_11_gram35_run32_eq : (box17501_11_gram35_run0.bind (run row17501Orientation.signs 4 0x2165516461546143)) = box17501_11_gram35_run32 := by decide +kernel

private theorem box17501_11_gram35_run : box17501_11_gram34_left.bind (run row17501Orientation.signs 36 0x2165516461546143214343626452643242656452643243212160613042536052613250314321619342535132503242b14381b2819180829692835362516261528132803221305320) = box17501_11_gram35_run32 :=
  run_from_eq row17501Orientation.signs 32 4 0x2165516461546143214343626452643242656452643243212160613042536052613250314321619342535132503242b14381b2819180829692835362516261528132803221305320 box17501_11_gram35_run0_eq (box17501_11_gram35_run32_eq)

def box17501_11_gram35 : Tree 12 := .close 36 0x2165516461546143214343626452643242656452643243212160613042536052613250314321619342535132503242b14381b2819180829692835362516261528132803221305320
private theorem box17501_11_gram35_checked : box17501_11_gram35.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram34_left = true :=
  Tree.checkToFrom_close_eq box17501_11_gram35_run (by decide +kernel)

private def box17501_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram34_right.bind (run row17501Orientation.signs 6 0x613061206083613280322130))).map Grid.toRows)
private def box17501_11_gram36_run0 : Option (Grid 12) := box17501_11_gram36_run0Rows.map Grid.ofRows
private theorem box17501_11_gram36_run0_eq : (box17501_11_gram34_right.bind (run row17501Orientation.signs 6 0x613061206083613280322130)) = box17501_11_gram36_run0 := by decide +kernel

private theorem box17501_11_gram36_run : box17501_11_gram34_right.bind (run row17501Orientation.signs 6 0x613061206083613280322130) = box17501_11_gram36_run0 :=
  box17501_11_gram36_run0_eq

def box17501_11_gram36 : Tree 12 := .close 6 0x613061206083613280322130
private theorem box17501_11_gram36_checked : box17501_11_gram36.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram34_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram36_run (by decide +kernel)

def box17501_11_gram34 : Tree 12 := .split 7 0x8296619391809283803280969863 2 3 (40168914410272) box17501_11_gram35 box17501_11_gram36
private theorem box17501_11_gram34_checked : box17501_11_gram34.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram33_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram34_run box17501_11_gram34_left_eq box17501_11_gram34_right_eq box17501_11_gram35_checked box17501_11_gram36_checked

private def box17501_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram33_right.bind (run row17501Orientation.signs 5 0x10636152216061306183))).map Grid.toRows)
private def box17501_11_gram37_run0 : Option (Grid 12) := box17501_11_gram37_run0Rows.map Grid.ofRows
private theorem box17501_11_gram37_run0_eq : (box17501_11_gram33_right.bind (run row17501Orientation.signs 5 0x10636152216061306183)) = box17501_11_gram37_run0 := by decide +kernel

private theorem box17501_11_gram37_run : box17501_11_gram33_right.bind (run row17501Orientation.signs 5 0x10636152216061306183) = box17501_11_gram37_run0 :=
  box17501_11_gram37_run0_eq

def box17501_11_gram37 : Tree 12 := .close 5 0x10636152216061306183
private theorem box17501_11_gram37_checked : box17501_11_gram37.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram37_run (by decide +kernel)

def box17501_11_gram33 : Tree 12 := .split 1 0x2130 3 6 (-94017899261327) box17501_11_gram34 box17501_11_gram37
private theorem box17501_11_gram33_checked : box17501_11_gram33.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram33_run box17501_11_gram33_left_eq box17501_11_gram33_right_eq box17501_11_gram34_checked box17501_11_gram37_checked

private def box17501_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram32_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_11_gram38_run0 : Option (Grid 12) := box17501_11_gram38_run0Rows.map Grid.ofRows
private theorem box17501_11_gram38_run0_eq : (box17501_11_gram32_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_11_gram38_run0 := by decide +kernel

private theorem box17501_11_gram38_run : box17501_11_gram32_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_11_gram38_run0 :=
  box17501_11_gram38_run0_eq

def box17501_11_gram38 : Tree 12 := .close 3 0x324143212130
private theorem box17501_11_gram38_checked : box17501_11_gram38.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram38_run (by decide +kernel)

def box17501_11_gram32 : Tree 12 := .split 0 0x0 2 3 (54841858415446) box17501_11_gram33 box17501_11_gram38
private theorem box17501_11_gram32_checked : box17501_11_gram32.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram32_run box17501_11_gram32_left_eq box17501_11_gram32_right_eq box17501_11_gram33_checked box17501_11_gram38_checked

private def box17501_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram31_right.bind (run row17501Orientation.signs 4 0x6152216061306183))).map Grid.toRows)
private def box17501_11_gram39_run0 : Option (Grid 12) := box17501_11_gram39_run0Rows.map Grid.ofRows
private theorem box17501_11_gram39_run0_eq : (box17501_11_gram31_right.bind (run row17501Orientation.signs 4 0x6152216061306183)) = box17501_11_gram39_run0 := by decide +kernel

private theorem box17501_11_gram39_run : box17501_11_gram31_right.bind (run row17501Orientation.signs 4 0x6152216061306183) = box17501_11_gram39_run0 :=
  box17501_11_gram39_run0_eq

def box17501_11_gram39 : Tree 12 := .close 4 0x6152216061306183
private theorem box17501_11_gram39_checked : box17501_11_gram39.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram39_run (by decide +kernel)

def box17501_11_gram31 : Tree 12 := .split 1 0x2130 3 6 (-71177256309251) box17501_11_gram32 box17501_11_gram39
private theorem box17501_11_gram31_checked : box17501_11_gram31.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box17501_11_gram31_run box17501_11_gram31_left_eq box17501_11_gram31_right_eq box17501_11_gram32_checked box17501_11_gram39_checked

private def box17501_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17501_11_gram30_right.bind (run row17501Orientation.signs 3 0x324143212130))).map Grid.toRows)
private def box17501_11_gram40_run0 : Option (Grid 12) := box17501_11_gram40_run0Rows.map Grid.ofRows
private theorem box17501_11_gram40_run0_eq : (box17501_11_gram30_right.bind (run row17501Orientation.signs 3 0x324143212130)) = box17501_11_gram40_run0 := by decide +kernel

private theorem box17501_11_gram40_run : box17501_11_gram30_right.bind (run row17501Orientation.signs 3 0x324143212130) = box17501_11_gram40_run0 :=
  box17501_11_gram40_run0_eq

def box17501_11_gram40 : Tree 12 := .close 3 0x324143212130
private theorem box17501_11_gram40_checked : box17501_11_gram40.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box17501_11_gram40_run (by decide +kernel)

def box17501_11_gram30 : Tree 12 := .split 2 0x32805396 2 3 (84187746425794) box17501_11_gram31 box17501_11_gram40
private theorem box17501_11_gram30_checked : box17501_11_gram30.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box17501_11_gram30_run box17501_11_gram30_left_eq box17501_11_gram30_right_eq box17501_11_gram31_checked box17501_11_gram40_checked

def box17501_11_gram0 : Tree 12 := .split 7 0xb2874265438197a5649584b27382 3 6 (-116858542213403) box17501_11_gram1 box17501_11_gram30
private theorem box17501_11_gram0_checked : box17501_11_gram0.checkToFrom row17501Orientation.signs (fun _ => false) box17501_11_start = true :=
  Tree.checkToFrom_split_eq box17501_11_gram0_run box17501_11_gram0_left_eq box17501_11_gram0_right_eq box17501_11_gram1_checked box17501_11_gram30_checked

def box17501_11 : CoherenceTree 12 := .box box17501_11_gram0

theorem box17501_11_checked : box17501_11.withAngles row17501Pattern row17501Orientation.signs row17501Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17501Pattern) (s := row17501Orientation.signs) (cuts := row17501Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box17501_11_gram0)
    box17501_11_start_eq box17501_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
