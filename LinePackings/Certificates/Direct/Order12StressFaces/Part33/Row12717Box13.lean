module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12717Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12717 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12717_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12717Pattern row12717Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box12717_13_start : Option (Grid 12) := box12717_13_startRows.map Grid.ofRows
private theorem box12717_13_start_eq : (some (angleStart row12717Pattern row12717Cuts (208590549928640, 208959985835573))) = box12717_13_start := by decide +kernel

private def box12717_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_start.bind (run row12717Orientation.signs 32 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b384938491a79084a954b4938493a94398438743954391434031749853984398b3849384a354b49384939843874395435398439874955394b38493849083984395434381))).map Grid.toRows)
private def box12717_13_gram0_run0 : Option (Grid 12) := box12717_13_gram0_run0Rows.map Grid.ofRows
private theorem box12717_13_gram0_run0_eq : (box12717_13_start.bind (run row12717Orientation.signs 32 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b384938491a79084a954b4938493a94398438743954391434031749853984398b3849384a354b49384939843874395435398439874955394b38493849083984395434381)) = box12717_13_gram0_run0 := by decide +kernel

private def box12717_13_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram0_run0.bind (run row12717Orientation.signs 32 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b3849384))).map Grid.toRows)
private def box12717_13_gram0_run32 : Option (Grid 12) := box12717_13_gram0_run32Rows.map Grid.ofRows
private theorem box12717_13_gram0_run32_eq : (box12717_13_gram0_run0.bind (run row12717Orientation.signs 32 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b3849384)) = box12717_13_gram0_run32 := by decide +kernel

private def box12717_13_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram0_run32.bind (run row12717Orientation.signs 32 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b4937183))).map Grid.toRows)
private def box12717_13_gram0_run64 : Option (Grid 12) := box12717_13_gram0_run64Rows.map Grid.ofRows
private theorem box12717_13_gram0_run64_eq : (box12717_13_gram0_run32.bind (run row12717Orientation.signs 32 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b4937183)) = box12717_13_gram0_run64 := by decide +kernel

private def box12717_13_gram0_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram0_run64.bind (run row12717Orientation.signs 31 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084))).map Grid.toRows)
private def box12717_13_gram0_run96 : Option (Grid 12) := box12717_13_gram0_run96Rows.map Grid.ofRows
private theorem box12717_13_gram0_run96_eq : (box12717_13_gram0_run64.bind (run row12717Orientation.signs 31 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084)) = box12717_13_gram0_run96 := by decide +kernel

private theorem box12717_13_gram0_run : box12717_13_start.bind (run row12717Orientation.signs 127 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b384938491a79084a954b4938493a94398438743954391434031749853984398b3849384a354b49384939843874395435398439874955394b38493849083984395434381) = box12717_13_gram0_run96 :=
  run_from_eq row12717Orientation.signs 32 95 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b384938491a79084a954b4938493a94398438743954391434031749853984398b3849384a354b49384939843874395435398439874955394b38493849083984395434381 box12717_13_gram0_run0_eq (run_from_eq row12717Orientation.signs 32 63 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b3849384 box12717_13_gram0_run32_eq (run_from_eq row12717Orientation.signs 32 31 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b4937183 box12717_13_gram0_run64_eq (box12717_13_gram0_run96_eq)))

private def box12717_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_13_gram0_run96 0 0 3 10 (-148492799335926) false).map Grid.toRows)
private def box12717_13_gram0_left : Option (Grid 12) := box12717_13_gram0_leftRows.map Grid.ofRows
private theorem box12717_13_gram0_left_eq : splitChild? row12717Orientation.signs box12717_13_gram0_run96 0 0 3 10 (-148492799335926) false = box12717_13_gram0_left := by decide +kernel

private def box12717_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_13_gram0_run96 0 0 3 10 (-148492799335926) true).map Grid.toRows)
private def box12717_13_gram0_right : Option (Grid 12) := box12717_13_gram0_rightRows.map Grid.ofRows
private theorem box12717_13_gram0_right_eq : splitChild? row12717Orientation.signs box12717_13_gram0_run96 0 0 3 10 (-148492799335926) true = box12717_13_gram0_right := by decide +kernel

private theorem box12717_13_gram1_run : box12717_13_gram0_left.bind (run row12717Orientation.signs 0 0x0) = box12717_13_gram0_left :=
  run_from_zero row12717Orientation.signs 0 box12717_13_gram0_left

private def box12717_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_13_gram0_left 0 0 3 10 (-173440322314381) false).map Grid.toRows)
private def box12717_13_gram1_left : Option (Grid 12) := box12717_13_gram1_leftRows.map Grid.ofRows
private theorem box12717_13_gram1_left_eq : splitChild? row12717Orientation.signs box12717_13_gram0_left 0 0 3 10 (-173440322314381) false = box12717_13_gram1_left := by decide +kernel

private def box12717_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12717Orientation.signs box12717_13_gram0_left 0 0 3 10 (-173440322314381) true).map Grid.toRows)
private def box12717_13_gram1_right : Option (Grid 12) := box12717_13_gram1_rightRows.map Grid.ofRows
private theorem box12717_13_gram1_right_eq : splitChild? row12717Orientation.signs box12717_13_gram0_left 0 0 3 10 (-173440322314381) true = box12717_13_gram1_right := by decide +kernel

private def box12717_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram1_left.bind (run row12717Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12717_13_gram2_run0 : Option (Grid 12) := box12717_13_gram2_run0Rows.map Grid.ofRows
private theorem box12717_13_gram2_run0_eq : (box12717_13_gram1_left.bind (run row12717Orientation.signs 1 0xa031)) = box12717_13_gram2_run0 := by decide +kernel

private theorem box12717_13_gram2_run : box12717_13_gram1_left.bind (run row12717Orientation.signs 1 0xa031) = box12717_13_gram2_run0 :=
  box12717_13_gram2_run0_eq

def box12717_13_gram2 : Tree 12 := .close 1 0xa031
private theorem box12717_13_gram2_checked : box12717_13_gram2.checkToFrom row12717Orientation.signs (fun _ => false) box12717_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box12717_13_gram2_run (by decide +kernel)

private def box12717_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram1_right.bind (run row12717Orientation.signs 12 0x643064b996a163a160a1a67161a0612061a760a221a0a073))).map Grid.toRows)
private def box12717_13_gram3_run0 : Option (Grid 12) := box12717_13_gram3_run0Rows.map Grid.ofRows
private theorem box12717_13_gram3_run0_eq : (box12717_13_gram1_right.bind (run row12717Orientation.signs 12 0x643064b996a163a160a1a67161a0612061a760a221a0a073)) = box12717_13_gram3_run0 := by decide +kernel

private theorem box12717_13_gram3_run : box12717_13_gram1_right.bind (run row12717Orientation.signs 12 0x643064b996a163a160a1a67161a0612061a760a221a0a073) = box12717_13_gram3_run0 :=
  box12717_13_gram3_run0_eq

def box12717_13_gram3 : Tree 12 := .close 12 0x643064b996a163a160a1a67161a0612061a760a221a0a073
private theorem box12717_13_gram3_checked : box12717_13_gram3.checkToFrom row12717Orientation.signs (fun _ => false) box12717_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box12717_13_gram3_run (by decide +kernel)

def box12717_13_gram1 : Tree 12 := .split 0 0x0 3 10 (-173440322314381) box12717_13_gram2 box12717_13_gram3
private theorem box12717_13_gram1_checked : box12717_13_gram1.checkToFrom row12717Orientation.signs (fun _ => false) box12717_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box12717_13_gram1_run box12717_13_gram1_left_eq box12717_13_gram1_right_eq box12717_13_gram2_checked box12717_13_gram3_checked

private def box12717_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram0_right.bind (run row12717Orientation.signs 32 0x816361a286919861863161a021a06340613064b963b9b49893a791a761a7a395a19496b38493819371836073914360a293a763a791a78795a19470847183a07375a1))).map Grid.toRows)
private def box12717_13_gram4_run0 : Option (Grid 12) := box12717_13_gram4_run0Rows.map Grid.ofRows
private theorem box12717_13_gram4_run0_eq : (box12717_13_gram0_right.bind (run row12717Orientation.signs 32 0x816361a286919861863161a021a06340613064b963b9b49893a791a761a7a395a19496b38493819371836073914360a293a763a791a78795a19470847183a07375a1)) = box12717_13_gram4_run0 := by decide +kernel

private def box12717_13_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12717_13_gram4_run0.bind (run row12717Orientation.signs 1 0x8163))).map Grid.toRows)
private def box12717_13_gram4_run32 : Option (Grid 12) := box12717_13_gram4_run32Rows.map Grid.ofRows
private theorem box12717_13_gram4_run32_eq : (box12717_13_gram4_run0.bind (run row12717Orientation.signs 1 0x8163)) = box12717_13_gram4_run32 := by decide +kernel

private theorem box12717_13_gram4_run : box12717_13_gram0_right.bind (run row12717Orientation.signs 33 0x816361a286919861863161a021a06340613064b963b9b49893a791a761a7a395a19496b38493819371836073914360a293a763a791a78795a19470847183a07375a1) = box12717_13_gram4_run32 :=
  run_from_eq row12717Orientation.signs 32 1 0x816361a286919861863161a021a06340613064b963b9b49893a791a761a7a395a19496b38493819371836073914360a293a763a791a78795a19470847183a07375a1 box12717_13_gram4_run0_eq (box12717_13_gram4_run32_eq)

def box12717_13_gram4 : Tree 12 := .close 33 0x816361a286919861863161a021a06340613064b963b9b49893a791a761a7a395a19496b38493819371836073914360a293a763a791a78795a19470847183a07375a1
private theorem box12717_13_gram4_checked : box12717_13_gram4.checkToFrom row12717Orientation.signs (fun _ => false) box12717_13_gram0_right = true :=
  Tree.checkToFrom_close_eq box12717_13_gram4_run (by decide +kernel)

def box12717_13_gram0 : Tree 12 := .split 127 0x74a991a78795a395a1945194a954a0547183954375a164ba5398509891a78795ba94a1945194718350738743954375a17498539891a78795a19451947084a954b4938743954375a1539891a7a1945194b384b493718391a7879575a4a194b384a954b4937183954374a97498539891a7879575a4a194b384a954b49371838743954374a9b4987498539891a78795a194b38491a775a4a194a954b49384938193984387439543914381439043403174a974985398439891a7a194b384938491a79084a954b4938493a94398438743954391434031749853984398b3849384a354b49384939843874395435398439874955394b38493849083984395434381 3 10 (-148492799335926) box12717_13_gram1 box12717_13_gram4
private theorem box12717_13_gram0_checked : box12717_13_gram0.checkToFrom row12717Orientation.signs (fun _ => false) box12717_13_start = true :=
  Tree.checkToFrom_split_eq box12717_13_gram0_run box12717_13_gram0_left_eq box12717_13_gram0_right_eq box12717_13_gram1_checked box12717_13_gram4_checked

def box12717_13 : CoherenceTree 12 := .box box12717_13_gram0

theorem box12717_13_checked : box12717_13.withAngles row12717Pattern row12717Orientation.signs row12717Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12717Pattern) (s := row12717Orientation.signs) (cuts := row12717Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box12717_13_gram0)
    box12717_13_start_eq box12717_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
