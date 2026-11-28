module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box11138_1_start : Option (Grid 12) := box11138_1_startRows.map Grid.ofRows
private theorem box11138_1_start_eq : (some (angleStart row11138Pattern row11138Cuts (204157319045446, 204526754952379))) = box11138_1_start := by decide +kernel

private theorem box11138_1_gram0_run : box11138_1_start.bind (run row11138Orientation.signs 0 0x0) = box11138_1_start :=
  run_from_zero row11138Orientation.signs 0 box11138_1_start

private def box11138_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_start 0 0 3 4 (99146760894470) false).map Grid.toRows)
private def box11138_1_gram0_left : Option (Grid 12) := box11138_1_gram0_leftRows.map Grid.ofRows
private theorem box11138_1_gram0_left_eq : splitChild? row11138Orientation.signs box11138_1_start 0 0 3 4 (99146760894470) false = box11138_1_gram0_left := by decide +kernel

private def box11138_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_start 0 0 3 4 (99146760894470) true).map Grid.toRows)
private def box11138_1_gram0_right : Option (Grid 12) := box11138_1_gram0_rightRows.map Grid.ofRows
private theorem box11138_1_gram0_right_eq : splitChild? row11138Orientation.signs box11138_1_start 0 0 3 4 (99146760894470) true = box11138_1_gram0_right := by decide +kernel

private def box11138_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_1_gram1_run0 : Option (Grid 12) := box11138_1_gram1_run0Rows.map Grid.ofRows
private theorem box11138_1_gram1_run0_eq : (box11138_1_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_1_gram1_run0 := by decide +kernel

private theorem box11138_1_gram1_run : box11138_1_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_1_gram1_run0 :=
  box11138_1_gram1_run0_eq

private def box11138_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram1_run0 0 0 4 7 (-123017388743602) false).map Grid.toRows)
private def box11138_1_gram1_left : Option (Grid 12) := box11138_1_gram1_leftRows.map Grid.ofRows
private theorem box11138_1_gram1_left_eq : splitChild? row11138Orientation.signs box11138_1_gram1_run0 0 0 4 7 (-123017388743602) false = box11138_1_gram1_left := by decide +kernel

private def box11138_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram1_run0 0 0 4 7 (-123017388743602) true).map Grid.toRows)
private def box11138_1_gram1_right : Option (Grid 12) := box11138_1_gram1_rightRows.map Grid.ofRows
private theorem box11138_1_gram1_right_eq : splitChild? row11138Orientation.signs box11138_1_gram1_run0 0 0 4 7 (-123017388743602) true = box11138_1_gram1_right := by decide +kernel

private theorem box11138_1_gram2_run : box11138_1_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_1_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_1_gram1_left

private def box11138_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram1_left 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11138_1_gram2_left : Option (Grid 12) := box11138_1_gram2_leftRows.map Grid.ofRows
private theorem box11138_1_gram2_left_eq : splitChild? row11138Orientation.signs box11138_1_gram1_left 0 0 3 4 (56913747562055) false = box11138_1_gram2_left := by decide +kernel

private def box11138_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram1_left 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11138_1_gram2_right : Option (Grid 12) := box11138_1_gram2_rightRows.map Grid.ofRows
private theorem box11138_1_gram2_right_eq : splitChild? row11138Orientation.signs box11138_1_gram1_left 0 0 3 4 (56913747562055) true = box11138_1_gram2_right := by decide +kernel

private def box11138_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031))).map Grid.toRows)
private def box11138_1_gram3_run0 : Option (Grid 12) := box11138_1_gram3_run0Rows.map Grid.ofRows
private theorem box11138_1_gram3_run0_eq : (box11138_1_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031)) = box11138_1_gram3_run0 := by decide +kernel

private theorem box11138_1_gram3_run : box11138_1_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031) = box11138_1_gram3_run0 :=
  box11138_1_gram3_run0_eq

private def box11138_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram3_run0 0 0 4 7 (-163772071847991) false).map Grid.toRows)
private def box11138_1_gram3_left : Option (Grid 12) := box11138_1_gram3_leftRows.map Grid.ofRows
private theorem box11138_1_gram3_left_eq : splitChild? row11138Orientation.signs box11138_1_gram3_run0 0 0 4 7 (-163772071847991) false = box11138_1_gram3_left := by decide +kernel

private def box11138_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram3_run0 0 0 4 7 (-163772071847991) true).map Grid.toRows)
private def box11138_1_gram3_right : Option (Grid 12) := box11138_1_gram3_rightRows.map Grid.ofRows
private theorem box11138_1_gram3_right_eq : splitChild? row11138Orientation.signs box11138_1_gram3_run0 0 0 4 7 (-163772071847991) true = box11138_1_gram3_right := by decide +kernel

private def box11138_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram3_left.bind (run row11138Orientation.signs 2 0x63a7a674))).map Grid.toRows)
private def box11138_1_gram4_run0 : Option (Grid 12) := box11138_1_gram4_run0Rows.map Grid.ofRows
private theorem box11138_1_gram4_run0_eq : (box11138_1_gram3_left.bind (run row11138Orientation.signs 2 0x63a7a674)) = box11138_1_gram4_run0 := by decide +kernel

private theorem box11138_1_gram4_run : box11138_1_gram3_left.bind (run row11138Orientation.signs 2 0x63a7a674) = box11138_1_gram4_run0 :=
  box11138_1_gram4_run0_eq

private def box11138_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram4_run0 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11138_1_gram4_left : Option (Grid 12) := box11138_1_gram4_leftRows.map Grid.ofRows
private theorem box11138_1_gram4_left_eq : splitChild? row11138Orientation.signs box11138_1_gram4_run0 0 0 3 4 (35797240895847) false = box11138_1_gram4_left := by decide +kernel

private def box11138_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram4_run0 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11138_1_gram4_right : Option (Grid 12) := box11138_1_gram4_rightRows.map Grid.ofRows
private theorem box11138_1_gram4_right_eq : splitChild? row11138Orientation.signs box11138_1_gram4_run0 0 0 3 4 (35797240895847) true = box11138_1_gram4_right := by decide +kernel

private def box11138_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031))).map Grid.toRows)
private def box11138_1_gram5_run0 : Option (Grid 12) := box11138_1_gram5_run0Rows.map Grid.ofRows
private theorem box11138_1_gram5_run0_eq : (box11138_1_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031)) = box11138_1_gram5_run0 := by decide +kernel

private theorem box11138_1_gram5_run : box11138_1_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031) = box11138_1_gram5_run0 :=
  box11138_1_gram5_run0_eq

private def box11138_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram5_run0 0 0 4 7 (-184149413400185) false).map Grid.toRows)
private def box11138_1_gram5_left : Option (Grid 12) := box11138_1_gram5_leftRows.map Grid.ofRows
private theorem box11138_1_gram5_left_eq : splitChild? row11138Orientation.signs box11138_1_gram5_run0 0 0 4 7 (-184149413400185) false = box11138_1_gram5_left := by decide +kernel

private def box11138_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram5_run0 0 0 4 7 (-184149413400185) true).map Grid.toRows)
private def box11138_1_gram5_right : Option (Grid 12) := box11138_1_gram5_rightRows.map Grid.ofRows
private theorem box11138_1_gram5_right_eq : splitChild? row11138Orientation.signs box11138_1_gram5_run0 0 0 4 7 (-184149413400185) true = box11138_1_gram5_right := by decide +kernel

private def box11138_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_1_gram6_run0 : Option (Grid 12) := box11138_1_gram6_run0Rows.map Grid.ofRows
private theorem box11138_1_gram6_run0_eq : (box11138_1_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_1_gram6_run0 := by decide +kernel

private theorem box11138_1_gram6_run : box11138_1_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_1_gram6_run0 :=
  box11138_1_gram6_run0_eq

def box11138_1_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_1_gram6_checked : box11138_1_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_1_gram6_run (by decide +kernel)

private def box11138_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram5_right.bind (run row11138Orientation.signs 32 0xb483b34284b9b2a5ba93b493b483b243b342b2a5b384ba93b493b243b398936484b998a76384b493a84384b9b39898a7a9649364a84384a763a7a697a876a67493749764))).map Grid.toRows)
private def box11138_1_gram7_run0 : Option (Grid 12) := box11138_1_gram7_run0Rows.map Grid.ofRows
private theorem box11138_1_gram7_run0_eq : (box11138_1_gram5_right.bind (run row11138Orientation.signs 32 0xb483b34284b9b2a5ba93b493b483b243b342b2a5b384ba93b493b243b398936484b998a76384b493a84384b9b39898a7a9649364a84384a763a7a697a876a67493749764)) = box11138_1_gram7_run0 := by decide +kernel

private def box11138_1_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram7_run0.bind (run row11138Orientation.signs 2 0xb483b342))).map Grid.toRows)
private def box11138_1_gram7_run32 : Option (Grid 12) := box11138_1_gram7_run32Rows.map Grid.ofRows
private theorem box11138_1_gram7_run32_eq : (box11138_1_gram7_run0.bind (run row11138Orientation.signs 2 0xb483b342)) = box11138_1_gram7_run32 := by decide +kernel

private theorem box11138_1_gram7_run : box11138_1_gram5_right.bind (run row11138Orientation.signs 34 0xb483b34284b9b2a5ba93b493b483b243b342b2a5b384ba93b493b243b398936484b998a76384b493a84384b9b39898a7a9649364a84384a763a7a697a876a67493749764) = box11138_1_gram7_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0xb483b34284b9b2a5ba93b493b483b243b342b2a5b384ba93b493b243b398936484b998a76384b493a84384b9b39898a7a9649364a84384a763a7a697a876a67493749764 box11138_1_gram7_run0_eq (box11138_1_gram7_run32_eq)

def box11138_1_gram7 : Tree 12 := .close 34 0xb483b34284b9b2a5ba93b493b483b243b342b2a5b384ba93b493b243b398936484b998a76384b493a84384b9b39898a7a9649364a84384a763a7a697a876a67493749764
private theorem box11138_1_gram7_checked : box11138_1_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram7_run (by decide +kernel)

def box11138_1_gram5 : Tree 12 := .split 4 0xa243324084734031 4 7 (-184149413400185) box11138_1_gram6 box11138_1_gram7
private theorem box11138_1_gram5_checked : box11138_1_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram5_run box11138_1_gram5_left_eq box11138_1_gram5_right_eq box11138_1_gram6_checked box11138_1_gram7_checked

private def box11138_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram4_right.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b3949374a964986497649364b4937483b482824084b9b39898a763a7a69782a5a67493749764b254a273827380734263a843a24370436342a8403240743085b470a493648473a04370434031))).map Grid.toRows)
private def box11138_1_gram8_run0 : Option (Grid 12) := box11138_1_gram8_run0Rows.map Grid.ofRows
private theorem box11138_1_gram8_run0_eq : (box11138_1_gram4_right.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b3949374a964986497649364b4937483b482824084b9b39898a763a7a69782a5a67493749764b254a273827380734263a843a24370436342a8403240743085b470a493648473a04370434031)) = box11138_1_gram8_run0 := by decide +kernel

private def box11138_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram8_run0.bind (run row11138Orientation.signs 10 0x43b993b8b39898a7b3949374a964986497649364))).map Grid.toRows)
private def box11138_1_gram8_run32 : Option (Grid 12) := box11138_1_gram8_run32Rows.map Grid.ofRows
private theorem box11138_1_gram8_run32_eq : (box11138_1_gram8_run0.bind (run row11138Orientation.signs 10 0x43b993b8b39898a7b3949374a964986497649364)) = box11138_1_gram8_run32 := by decide +kernel

private theorem box11138_1_gram8_run : box11138_1_gram4_right.bind (run row11138Orientation.signs 42 0x43b993b8b39898a7b3949374a964986497649364b4937483b482824084b9b39898a763a7a69782a5a67493749764b254a273827380734263a843a24370436342a8403240743085b470a493648473a04370434031) = box11138_1_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 10 0x43b993b8b39898a7b3949374a964986497649364b4937483b482824084b9b39898a763a7a69782a5a67493749764b254a273827380734263a843a24370436342a8403240743085b470a493648473a04370434031 box11138_1_gram8_run0_eq (box11138_1_gram8_run32_eq)

def box11138_1_gram8 : Tree 12 := .close 42 0x43b993b8b39898a7b3949374a964986497649364b4937483b482824084b9b39898a763a7a69782a5a67493749764b254a273827380734263a843a24370436342a8403240743085b470a493648473a04370434031
private theorem box11138_1_gram8_checked : box11138_1_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram8_run (by decide +kernel)

def box11138_1_gram4 : Tree 12 := .split 2 0x63a7a674 3 4 (35797240895847) box11138_1_gram5 box11138_1_gram8
private theorem box11138_1_gram4_checked : box11138_1_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram4_run box11138_1_gram4_left_eq box11138_1_gram4_right_eq box11138_1_gram5_checked box11138_1_gram8_checked

private def box11138_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram3_right.bind (run row11138Orientation.signs 2 0xa6979764))).map Grid.toRows)
private def box11138_1_gram9_run0 : Option (Grid 12) := box11138_1_gram9_run0Rows.map Grid.ofRows
private theorem box11138_1_gram9_run0_eq : (box11138_1_gram3_right.bind (run row11138Orientation.signs 2 0xa6979764)) = box11138_1_gram9_run0 := by decide +kernel

private theorem box11138_1_gram9_run : box11138_1_gram3_right.bind (run row11138Orientation.signs 2 0xa6979764) = box11138_1_gram9_run0 :=
  box11138_1_gram9_run0_eq

private def box11138_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram9_run0 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11138_1_gram9_left : Option (Grid 12) := box11138_1_gram9_leftRows.map Grid.ofRows
private theorem box11138_1_gram9_left_eq : splitChild? row11138Orientation.signs box11138_1_gram9_run0 0 0 3 4 (35797240895847) false = box11138_1_gram9_left := by decide +kernel

private def box11138_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram9_run0 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11138_1_gram9_right : Option (Grid 12) := box11138_1_gram9_rightRows.map Grid.ofRows
private theorem box11138_1_gram9_right_eq : splitChild? row11138Orientation.signs box11138_1_gram9_run0 0 0 3 4 (35797240895847) true = box11138_1_gram9_right := by decide +kernel

private def box11138_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram9_left.bind (run row11138Orientation.signs 5 0x827372a3a24332404031))).map Grid.toRows)
private def box11138_1_gram10_run0 : Option (Grid 12) := box11138_1_gram10_run0Rows.map Grid.ofRows
private theorem box11138_1_gram10_run0_eq : (box11138_1_gram9_left.bind (run row11138Orientation.signs 5 0x827372a3a24332404031)) = box11138_1_gram10_run0 := by decide +kernel

private theorem box11138_1_gram10_run : box11138_1_gram9_left.bind (run row11138Orientation.signs 5 0x827372a3a24332404031) = box11138_1_gram10_run0 :=
  box11138_1_gram10_run0_eq

private def box11138_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram10_run0 0 0 4 7 (-143394730295797) false).map Grid.toRows)
private def box11138_1_gram10_left : Option (Grid 12) := box11138_1_gram10_leftRows.map Grid.ofRows
private theorem box11138_1_gram10_left_eq : splitChild? row11138Orientation.signs box11138_1_gram10_run0 0 0 4 7 (-143394730295797) false = box11138_1_gram10_left := by decide +kernel

private def box11138_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram10_run0 0 0 4 7 (-143394730295797) true).map Grid.toRows)
private def box11138_1_gram10_right : Option (Grid 12) := box11138_1_gram10_rightRows.map Grid.ofRows
private theorem box11138_1_gram10_right_eq : splitChild? row11138Orientation.signs box11138_1_gram10_run0 0 0 4 7 (-143394730295797) true = box11138_1_gram10_right := by decide +kernel

private def box11138_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram10_left.bind (run row11138Orientation.signs 22 0x84b998a7a84384b998a7a843847384b998a7a84384a7a872b4a9a964824384a7a87663a4a674937497648473))).map Grid.toRows)
private def box11138_1_gram11_run0 : Option (Grid 12) := box11138_1_gram11_run0Rows.map Grid.ofRows
private theorem box11138_1_gram11_run0_eq : (box11138_1_gram10_left.bind (run row11138Orientation.signs 22 0x84b998a7a84384b998a7a843847384b998a7a84384a7a872b4a9a964824384a7a87663a4a674937497648473)) = box11138_1_gram11_run0 := by decide +kernel

private theorem box11138_1_gram11_run : box11138_1_gram10_left.bind (run row11138Orientation.signs 22 0x84b998a7a84384b998a7a843847384b998a7a84384a7a872b4a9a964824384a7a87663a4a674937497648473) = box11138_1_gram11_run0 :=
  box11138_1_gram11_run0_eq

private def box11138_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram11_run0 0 0 3 4 (25238987562743) false).map Grid.toRows)
private def box11138_1_gram11_left : Option (Grid 12) := box11138_1_gram11_leftRows.map Grid.ofRows
private theorem box11138_1_gram11_left_eq : splitChild? row11138Orientation.signs box11138_1_gram11_run0 0 0 3 4 (25238987562743) false = box11138_1_gram11_left := by decide +kernel

private def box11138_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram11_run0 0 0 3 4 (25238987562743) true).map Grid.toRows)
private def box11138_1_gram11_right : Option (Grid 12) := box11138_1_gram11_rightRows.map Grid.ofRows
private theorem box11138_1_gram11_right_eq : splitChild? row11138Orientation.signs box11138_1_gram11_run0 0 0 3 4 (25238987562743) true = box11138_1_gram11_right := by decide +kernel

private def box11138_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram11_left.bind (run row11138Orientation.signs 23 0xb394b384b493b48282b9b3849264b493b2439372b39898a7428672849364a8439243824332406374847393414031))).map Grid.toRows)
private def box11138_1_gram12_run0 : Option (Grid 12) := box11138_1_gram12_run0Rows.map Grid.ofRows
private theorem box11138_1_gram12_run0_eq : (box11138_1_gram11_left.bind (run row11138Orientation.signs 23 0xb394b384b493b48282b9b3849264b493b2439372b39898a7428672849364a8439243824332406374847393414031)) = box11138_1_gram12_run0 := by decide +kernel

private theorem box11138_1_gram12_run : box11138_1_gram11_left.bind (run row11138Orientation.signs 23 0xb394b384b493b48282b9b3849264b493b2439372b39898a7428672849364a8439243824332406374847393414031) = box11138_1_gram12_run0 :=
  box11138_1_gram12_run0_eq

def box11138_1_gram12 : Tree 12 := .close 23 0xb394b384b493b48282b9b3849264b493b2439372b39898a7428672849364a8439243824332406374847393414031
private theorem box11138_1_gram12_checked : box11138_1_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box11138_1_gram12_run (by decide +kernel)

private def box11138_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram11_right.bind (run row11138Orientation.signs 20 0x82b998a79286b2a5a843b243a243824384628240324084b9b39898a7937493648473a84380434031))).map Grid.toRows)
private def box11138_1_gram13_run0 : Option (Grid 12) := box11138_1_gram13_run0Rows.map Grid.ofRows
private theorem box11138_1_gram13_run0_eq : (box11138_1_gram11_right.bind (run row11138Orientation.signs 20 0x82b998a79286b2a5a843b243a243824384628240324084b9b39898a7937493648473a84380434031)) = box11138_1_gram13_run0 := by decide +kernel

private theorem box11138_1_gram13_run : box11138_1_gram11_right.bind (run row11138Orientation.signs 20 0x82b998a79286b2a5a843b243a243824384628240324084b9b39898a7937493648473a84380434031) = box11138_1_gram13_run0 :=
  box11138_1_gram13_run0_eq

def box11138_1_gram13 : Tree 12 := .close 20 0x82b998a79286b2a5a843b243a243824384628240324084b9b39898a7937493648473a84380434031
private theorem box11138_1_gram13_checked : box11138_1_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram13_run (by decide +kernel)

def box11138_1_gram11 : Tree 12 := .split 22 0x84b998a7a84384b998a7a843847384b998a7a84384a7a872b4a9a964824384a7a87663a4a674937497648473 3 4 (25238987562743) box11138_1_gram12 box11138_1_gram13
private theorem box11138_1_gram11_checked : box11138_1_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram10_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram11_run box11138_1_gram11_left_eq box11138_1_gram11_right_eq box11138_1_gram12_checked box11138_1_gram13_checked

private def box11138_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram10_right.bind (run row11138Orientation.signs 32 0xb284b25454a3b493827393725342b384327454a392a372a3847384a753a7a3979374936454a2a8725362b4a96374a964824365a284a7a29663a4a67497647264))).map Grid.toRows)
private def box11138_1_gram14_run0 : Option (Grid 12) := box11138_1_gram14_run0Rows.map Grid.ofRows
private theorem box11138_1_gram14_run0_eq : (box11138_1_gram10_right.bind (run row11138Orientation.signs 32 0xb284b25454a3b493827393725342b384327454a392a372a3847384a753a7a3979374936454a2a8725362b4a96374a964824365a284a7a29663a4a67497647264)) = box11138_1_gram14_run0 := by decide +kernel

private theorem box11138_1_gram14_run : box11138_1_gram10_right.bind (run row11138Orientation.signs 32 0xb284b25454a3b493827393725342b384327454a392a372a3847384a753a7a3979374936454a2a8725362b4a96374a964824365a284a7a29663a4a67497647264) = box11138_1_gram14_run0 :=
  box11138_1_gram14_run0_eq

def box11138_1_gram14 : Tree 12 := .close 32 0xb284b25454a3b493827393725342b384327454a392a372a3847384a753a7a3979374936454a2a8725362b4a96374a964824365a284a7a29663a4a67497647264
private theorem box11138_1_gram14_checked : box11138_1_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram14_run (by decide +kernel)

def box11138_1_gram10 : Tree 12 := .split 5 0x827372a3a24332404031 4 7 (-143394730295797) box11138_1_gram11 box11138_1_gram14
private theorem box11138_1_gram10_checked : box11138_1_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram10_run box11138_1_gram10_left_eq box11138_1_gram10_right_eq box11138_1_gram11_checked box11138_1_gram14_checked

private def box11138_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram9_right.bind (run row11138Orientation.signs 32 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a87254a08540824084b998a7804350a2a872846254a084a7a2738273824350a2a8727261824084a7a96472a3a2738273a863a643a2432143634232408473a0434031))).map Grid.toRows)
private def box11138_1_gram15_run0 : Option (Grid 12) := box11138_1_gram15_run0Rows.map Grid.ofRows
private theorem box11138_1_gram15_run0_eq : (box11138_1_gram9_right.bind (run row11138Orientation.signs 32 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a87254a08540824084b998a7804350a2a872846254a084a7a2738273824350a2a8727261824084a7a96472a3a2738273a863a643a2432143634232408473a0434031)) = box11138_1_gram15_run0 := by decide +kernel

private def box11138_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram15_run0.bind (run row11138Orientation.signs 17 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a872))).map Grid.toRows)
private def box11138_1_gram15_run32 : Option (Grid 12) := box11138_1_gram15_run32Rows.map Grid.ofRows
private theorem box11138_1_gram15_run32_eq : (box11138_1_gram15_run0.bind (run row11138Orientation.signs 17 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a872)) = box11138_1_gram15_run32 := by decide +kernel

private theorem box11138_1_gram15_run : box11138_1_gram9_right.bind (run row11138Orientation.signs 49 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a87254a08540824084b998a7804350a2a872846254a084a7a2738273824350a2a8727261824084a7a96472a3a2738273a863a643a2432143634232408473a0434031) = box11138_1_gram15_run32 :=
  run_from_eq row11138Orientation.signs 32 17 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a87254a08540824084b998a7804350a2a872846254a084a7a2738273824350a2a8727261824084a7a96472a3a2738273a863a643a2432143634232408473a0434031 box11138_1_gram15_run0_eq (box11138_1_gram15_run32_eq)

def box11138_1_gram15 : Tree 12 := .close 49 0x50a4a07474837083a0435482408280427042843242808540842082a582438043a87254a08540824084b998a7804350a2a872846254a084a7a2738273824350a2a8727261824084a7a96472a3a2738273a863a643a2432143634232408473a0434031
private theorem box11138_1_gram15_checked : box11138_1_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram15_run (by decide +kernel)

def box11138_1_gram9 : Tree 12 := .split 2 0xa6979764 3 4 (35797240895847) box11138_1_gram10 box11138_1_gram15
private theorem box11138_1_gram9_checked : box11138_1_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_1_gram9_run box11138_1_gram9_left_eq box11138_1_gram9_right_eq box11138_1_gram10_checked box11138_1_gram15_checked

def box11138_1_gram3 : Tree 12 := .split 4 0xa042a24332404031 4 7 (-163772071847991) box11138_1_gram4 box11138_1_gram9
private theorem box11138_1_gram3_checked : box11138_1_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram3_run box11138_1_gram3_left_eq box11138_1_gram3_right_eq box11138_1_gram4_checked box11138_1_gram9_checked

private def box11138_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram2_right.bind (run row11138Orientation.signs 12 0x8462824084a78273a8637261a67421436342324074304031))).map Grid.toRows)
private def box11138_1_gram16_run0 : Option (Grid 12) := box11138_1_gram16_run0Rows.map Grid.ofRows
private theorem box11138_1_gram16_run0_eq : (box11138_1_gram2_right.bind (run row11138Orientation.signs 12 0x8462824084a78273a8637261a67421436342324074304031)) = box11138_1_gram16_run0 := by decide +kernel

private theorem box11138_1_gram16_run : box11138_1_gram2_right.bind (run row11138Orientation.signs 12 0x8462824084a78273a8637261a67421436342324074304031) = box11138_1_gram16_run0 :=
  box11138_1_gram16_run0_eq

private def box11138_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram16_run0 0 0 4 7 (-149244621424041) false).map Grid.toRows)
private def box11138_1_gram16_left : Option (Grid 12) := box11138_1_gram16_leftRows.map Grid.ofRows
private theorem box11138_1_gram16_left_eq : splitChild? row11138Orientation.signs box11138_1_gram16_run0 0 0 4 7 (-149244621424041) false = box11138_1_gram16_left := by decide +kernel

private def box11138_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram16_run0 0 0 4 7 (-149244621424041) true).map Grid.toRows)
private def box11138_1_gram16_right : Option (Grid 12) := box11138_1_gram16_rightRows.map Grid.ofRows
private theorem box11138_1_gram16_right_eq : splitChild? row11138Orientation.signs box11138_1_gram16_run0 0 0 4 7 (-149244621424041) true = box11138_1_gram16_right := by decide +kernel

private def box11138_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram16_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_1_gram17_run0 : Option (Grid 12) := box11138_1_gram17_run0Rows.map Grid.ofRows
private theorem box11138_1_gram17_run0_eq : (box11138_1_gram16_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_1_gram17_run0 := by decide +kernel

private theorem box11138_1_gram17_run : box11138_1_gram16_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_1_gram17_run0 :=
  box11138_1_gram17_run0_eq

def box11138_1_gram17 : Tree 12 := .close 1 0x7043
private theorem box11138_1_gram17_checked : box11138_1_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box11138_1_gram17_run (by decide +kernel)

private def box11138_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram16_right.bind (run row11138Orientation.signs 19 0x8462824084b9b4828462824084b998a7a964a8638462824084b998a7a974a674976484628240))).map Grid.toRows)
private def box11138_1_gram18_run0 : Option (Grid 12) := box11138_1_gram18_run0Rows.map Grid.ofRows
private theorem box11138_1_gram18_run0_eq : (box11138_1_gram16_right.bind (run row11138Orientation.signs 19 0x8462824084b9b4828462824084b998a7a964a8638462824084b998a7a974a674976484628240)) = box11138_1_gram18_run0 := by decide +kernel

private theorem box11138_1_gram18_run : box11138_1_gram16_right.bind (run row11138Orientation.signs 19 0x8462824084b9b4828462824084b998a7a964a8638462824084b998a7a974a674976484628240) = box11138_1_gram18_run0 :=
  box11138_1_gram18_run0_eq

def box11138_1_gram18 : Tree 12 := .close 19 0x8462824084b9b4828462824084b998a7a964a8638462824084b998a7a974a674976484628240
private theorem box11138_1_gram18_checked : box11138_1_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram18_run (by decide +kernel)

def box11138_1_gram16 : Tree 12 := .split 12 0x8462824084a78273a8637261a67421436342324074304031 4 7 (-149244621424041) box11138_1_gram17 box11138_1_gram18
private theorem box11138_1_gram16_checked : box11138_1_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_1_gram16_run box11138_1_gram16_left_eq box11138_1_gram16_right_eq box11138_1_gram17_checked box11138_1_gram18_checked

def box11138_1_gram2 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11138_1_gram3 box11138_1_gram16
private theorem box11138_1_gram2_checked : box11138_1_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram2_run box11138_1_gram2_left_eq box11138_1_gram2_right_eq box11138_1_gram3_checked box11138_1_gram16_checked

private theorem box11138_1_gram19_run : box11138_1_gram1_right.bind (run row11138Orientation.signs 0 0x0) = box11138_1_gram1_right :=
  run_from_zero row11138Orientation.signs 0 box11138_1_gram1_right

private def box11138_1_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram1_right 0 0 3 4 (56913747562055) false).map Grid.toRows)
private def box11138_1_gram19_left : Option (Grid 12) := box11138_1_gram19_leftRows.map Grid.ofRows
private theorem box11138_1_gram19_left_eq : splitChild? row11138Orientation.signs box11138_1_gram1_right 0 0 3 4 (56913747562055) false = box11138_1_gram19_left := by decide +kernel

private def box11138_1_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram1_right 0 0 3 4 (56913747562055) true).map Grid.toRows)
private def box11138_1_gram19_right : Option (Grid 12) := box11138_1_gram19_rightRows.map Grid.ofRows
private theorem box11138_1_gram19_right_eq : splitChild? row11138Orientation.signs box11138_1_gram1_right 0 0 3 4 (56913747562055) true = box11138_1_gram19_right := by decide +kernel

private def box11138_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram19_left.bind (run row11138Orientation.signs 4 0x72a4a24332404031))).map Grid.toRows)
private def box11138_1_gram20_run0 : Option (Grid 12) := box11138_1_gram20_run0Rows.map Grid.ofRows
private theorem box11138_1_gram20_run0_eq : (box11138_1_gram19_left.bind (run row11138Orientation.signs 4 0x72a4a24332404031)) = box11138_1_gram20_run0 := by decide +kernel

private theorem box11138_1_gram20_run : box11138_1_gram19_left.bind (run row11138Orientation.signs 4 0x72a4a24332404031) = box11138_1_gram20_run0 :=
  box11138_1_gram20_run0_eq

private def box11138_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram20_run0 0 0 4 7 (-82262705639214) false).map Grid.toRows)
private def box11138_1_gram20_left : Option (Grid 12) := box11138_1_gram20_leftRows.map Grid.ofRows
private theorem box11138_1_gram20_left_eq : splitChild? row11138Orientation.signs box11138_1_gram20_run0 0 0 4 7 (-82262705639214) false = box11138_1_gram20_left := by decide +kernel

private def box11138_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram20_run0 0 0 4 7 (-82262705639214) true).map Grid.toRows)
private def box11138_1_gram20_right : Option (Grid 12) := box11138_1_gram20_rightRows.map Grid.ofRows
private theorem box11138_1_gram20_right_eq : splitChild? row11138Orientation.signs box11138_1_gram20_run0 0 0 4 7 (-82262705639214) true = box11138_1_gram20_right := by decide +kernel

private def box11138_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram20_left.bind (run row11138Orientation.signs 1 0x7264))).map Grid.toRows)
private def box11138_1_gram21_run0 : Option (Grid 12) := box11138_1_gram21_run0Rows.map Grid.ofRows
private theorem box11138_1_gram21_run0_eq : (box11138_1_gram20_left.bind (run row11138Orientation.signs 1 0x7264)) = box11138_1_gram21_run0 := by decide +kernel

private theorem box11138_1_gram21_run : box11138_1_gram20_left.bind (run row11138Orientation.signs 1 0x7264) = box11138_1_gram21_run0 :=
  box11138_1_gram21_run0_eq

private def box11138_1_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram21_run0 0 0 3 4 (35797240895847) false).map Grid.toRows)
private def box11138_1_gram21_left : Option (Grid 12) := box11138_1_gram21_leftRows.map Grid.ofRows
private theorem box11138_1_gram21_left_eq : splitChild? row11138Orientation.signs box11138_1_gram21_run0 0 0 3 4 (35797240895847) false = box11138_1_gram21_left := by decide +kernel

private def box11138_1_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram21_run0 0 0 3 4 (35797240895847) true).map Grid.toRows)
private def box11138_1_gram21_right : Option (Grid 12) := box11138_1_gram21_rightRows.map Grid.ofRows
private theorem box11138_1_gram21_right_eq : splitChild? row11138Orientation.signs box11138_1_gram21_run0 0 0 3 4 (35797240895847) true = box11138_1_gram21_right := by decide +kernel

private def box11138_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram21_left.bind (run row11138Orientation.signs 6 0x32a4a274327442a3a2737243))).map Grid.toRows)
private def box11138_1_gram22_run0 : Option (Grid 12) := box11138_1_gram22_run0Rows.map Grid.ofRows
private theorem box11138_1_gram22_run0_eq : (box11138_1_gram21_left.bind (run row11138Orientation.signs 6 0x32a4a274327442a3a2737243)) = box11138_1_gram22_run0 := by decide +kernel

private theorem box11138_1_gram22_run : box11138_1_gram21_left.bind (run row11138Orientation.signs 6 0x32a4a274327442a3a2737243) = box11138_1_gram22_run0 :=
  box11138_1_gram22_run0_eq

def box11138_1_gram22 : Tree 12 := .close 6 0x32a4a274327442a3a2737243
private theorem box11138_1_gram22_checked : box11138_1_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_1_gram22_run (by decide +kernel)

private def box11138_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram21_right.bind (run row11138Orientation.signs 9 0x7043704272a470a3a243a043a04240313240))).map Grid.toRows)
private def box11138_1_gram23_run0 : Option (Grid 12) := box11138_1_gram23_run0Rows.map Grid.ofRows
private theorem box11138_1_gram23_run0_eq : (box11138_1_gram21_right.bind (run row11138Orientation.signs 9 0x7043704272a470a3a243a043a04240313240)) = box11138_1_gram23_run0 := by decide +kernel

private theorem box11138_1_gram23_run : box11138_1_gram21_right.bind (run row11138Orientation.signs 9 0x7043704272a470a3a243a043a04240313240) = box11138_1_gram23_run0 :=
  box11138_1_gram23_run0_eq

def box11138_1_gram23 : Tree 12 := .close 9 0x7043704272a470a3a243a043a04240313240
private theorem box11138_1_gram23_checked : box11138_1_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram23_run (by decide +kernel)

def box11138_1_gram21 : Tree 12 := .split 1 0x7264 3 4 (35797240895847) box11138_1_gram22 box11138_1_gram23
private theorem box11138_1_gram21_checked : box11138_1_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram20_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram21_run box11138_1_gram21_left_eq box11138_1_gram21_right_eq box11138_1_gram22_checked box11138_1_gram23_checked

private def box11138_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram20_right.bind (run row11138Orientation.signs 4 0xa274726442737243))).map Grid.toRows)
private def box11138_1_gram24_run0 : Option (Grid 12) := box11138_1_gram24_run0Rows.map Grid.ofRows
private theorem box11138_1_gram24_run0_eq : (box11138_1_gram20_right.bind (run row11138Orientation.signs 4 0xa274726442737243)) = box11138_1_gram24_run0 := by decide +kernel

private theorem box11138_1_gram24_run : box11138_1_gram20_right.bind (run row11138Orientation.signs 4 0xa274726442737243) = box11138_1_gram24_run0 :=
  box11138_1_gram24_run0_eq

def box11138_1_gram24 : Tree 12 := .close 4 0xa274726442737243
private theorem box11138_1_gram24_checked : box11138_1_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram24_run (by decide +kernel)

def box11138_1_gram20 : Tree 12 := .split 4 0x72a4a24332404031 4 7 (-82262705639214) box11138_1_gram21 box11138_1_gram24
private theorem box11138_1_gram20_checked : box11138_1_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram19_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram20_run box11138_1_gram20_left_eq box11138_1_gram20_right_eq box11138_1_gram21_checked box11138_1_gram24_checked

private def box11138_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram19_right.bind (run row11138Orientation.signs 32 0x84a7a8728462a13282407264a2738273846274328240213084a74276726472a3a863a2432143a04384626342a04274328240324082304276927472a38273a243324084314031))).map Grid.toRows)
private def box11138_1_gram25_run0 : Option (Grid 12) := box11138_1_gram25_run0Rows.map Grid.ofRows
private theorem box11138_1_gram25_run0_eq : (box11138_1_gram19_right.bind (run row11138Orientation.signs 32 0x84a7a8728462a13282407264a2738273846274328240213084a74276726472a3a863a2432143a04384626342a04274328240324082304276927472a38273a243324084314031)) = box11138_1_gram25_run0 := by decide +kernel

private def box11138_1_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram25_run0.bind (run row11138Orientation.signs 3 0x84a7a8728462))).map Grid.toRows)
private def box11138_1_gram25_run32 : Option (Grid 12) := box11138_1_gram25_run32Rows.map Grid.ofRows
private theorem box11138_1_gram25_run32_eq : (box11138_1_gram25_run0.bind (run row11138Orientation.signs 3 0x84a7a8728462)) = box11138_1_gram25_run32 := by decide +kernel

private theorem box11138_1_gram25_run : box11138_1_gram19_right.bind (run row11138Orientation.signs 35 0x84a7a8728462a13282407264a2738273846274328240213084a74276726472a3a863a2432143a04384626342a04274328240324082304276927472a38273a243324084314031) = box11138_1_gram25_run32 :=
  run_from_eq row11138Orientation.signs 32 3 0x84a7a8728462a13282407264a2738273846274328240213084a74276726472a3a863a2432143a04384626342a04274328240324082304276927472a38273a243324084314031 box11138_1_gram25_run0_eq (box11138_1_gram25_run32_eq)

private def box11138_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram25_run32 0 0 4 7 (-90756827200755) false).map Grid.toRows)
private def box11138_1_gram25_left : Option (Grid 12) := box11138_1_gram25_leftRows.map Grid.ofRows
private theorem box11138_1_gram25_left_eq : splitChild? row11138Orientation.signs box11138_1_gram25_run32 0 0 4 7 (-90756827200755) false = box11138_1_gram25_left := by decide +kernel

private def box11138_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_1_gram25_run32 0 0 4 7 (-90756827200755) true).map Grid.toRows)
private def box11138_1_gram25_right : Option (Grid 12) := box11138_1_gram25_rightRows.map Grid.ofRows
private theorem box11138_1_gram25_right_eq : splitChild? row11138Orientation.signs box11138_1_gram25_run32 0 0 4 7 (-90756827200755) true = box11138_1_gram25_right := by decide +kernel

private def box11138_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram25_left.bind (run row11138Orientation.signs 32 0x826482438462824084b998a7b4828462a840824084b998a7b25482738462a8408240324084b998a7a0974276a96482738073a87284629062704272619041824084a761a460a4a674a174917497647264a87284628240))).map Grid.toRows)
private def box11138_1_gram26_run0 : Option (Grid 12) := box11138_1_gram26_run0Rows.map Grid.ofRows
private theorem box11138_1_gram26_run0_eq : (box11138_1_gram25_left.bind (run row11138Orientation.signs 32 0x826482438462824084b998a7b4828462a840824084b998a7b25482738462a8408240324084b998a7a0974276a96482738073a87284629062704272619041824084a761a460a4a674a174917497647264a87284628240)) = box11138_1_gram26_run0 := by decide +kernel

private def box11138_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram26_run0.bind (run row11138Orientation.signs 11 0x826482438462824084b998a7b4828462a840824084b9))).map Grid.toRows)
private def box11138_1_gram26_run32 : Option (Grid 12) := box11138_1_gram26_run32Rows.map Grid.ofRows
private theorem box11138_1_gram26_run32_eq : (box11138_1_gram26_run0.bind (run row11138Orientation.signs 11 0x826482438462824084b998a7b4828462a840824084b9)) = box11138_1_gram26_run32 := by decide +kernel

private theorem box11138_1_gram26_run : box11138_1_gram25_left.bind (run row11138Orientation.signs 43 0x826482438462824084b998a7b4828462a840824084b998a7b25482738462a8408240324084b998a7a0974276a96482738073a87284629062704272619041824084a761a460a4a674a174917497647264a87284628240) = box11138_1_gram26_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x826482438462824084b998a7b4828462a840824084b998a7b25482738462a8408240324084b998a7a0974276a96482738073a87284629062704272619041824084a761a460a4a674a174917497647264a87284628240 box11138_1_gram26_run0_eq (box11138_1_gram26_run32_eq)

def box11138_1_gram26 : Tree 12 := .close 43 0x826482438462824084b998a7b4828462a840824084b998a7b25482738462a8408240324084b998a7a0974276a96482738073a87284629062704272619041824084a761a460a4a674a174917497647264a87284628240
private theorem box11138_1_gram26_checked : box11138_1_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box11138_1_gram26_run (by decide +kernel)

private def box11138_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram25_right.bind (run row11138Orientation.signs 3 0x743242717241))).map Grid.toRows)
private def box11138_1_gram27_run0 : Option (Grid 12) := box11138_1_gram27_run0Rows.map Grid.ofRows
private theorem box11138_1_gram27_run0_eq : (box11138_1_gram25_right.bind (run row11138Orientation.signs 3 0x743242717241)) = box11138_1_gram27_run0 := by decide +kernel

private theorem box11138_1_gram27_run : box11138_1_gram25_right.bind (run row11138Orientation.signs 3 0x743242717241) = box11138_1_gram27_run0 :=
  box11138_1_gram27_run0_eq

def box11138_1_gram27 : Tree 12 := .close 3 0x743242717241
private theorem box11138_1_gram27_checked : box11138_1_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram27_run (by decide +kernel)

def box11138_1_gram25 : Tree 12 := .split 35 0x84a7a8728462a13282407264a2738273846274328240213084a74276726472a3a863a2432143a04384626342a04274328240324082304276927472a38273a243324084314031 4 7 (-90756827200755) box11138_1_gram26 box11138_1_gram27
private theorem box11138_1_gram25_checked : box11138_1_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram19_right = true :=
  Tree.checkToFrom_split_eq box11138_1_gram25_run box11138_1_gram25_left_eq box11138_1_gram25_right_eq box11138_1_gram26_checked box11138_1_gram27_checked

def box11138_1_gram19 : Tree 12 := .split 0 0x0 3 4 (56913747562055) box11138_1_gram20 box11138_1_gram25
private theorem box11138_1_gram19_checked : box11138_1_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_1_gram19_run box11138_1_gram19_left_eq box11138_1_gram19_right_eq box11138_1_gram20_checked box11138_1_gram25_checked

def box11138_1_gram1 : Tree 12 := .split 1 0x3210 4 7 (-123017388743602) box11138_1_gram2 box11138_1_gram19
private theorem box11138_1_gram1_checked : box11138_1_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_1_gram1_run box11138_1_gram1_left_eq box11138_1_gram1_right_eq box11138_1_gram2_checked box11138_1_gram19_checked

private def box11138_1_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_1_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_1_gram28_run0 : Option (Grid 12) := box11138_1_gram28_run0Rows.map Grid.ofRows
private theorem box11138_1_gram28_run0_eq : (box11138_1_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_1_gram28_run0 := by decide +kernel

private theorem box11138_1_gram28_run : box11138_1_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_1_gram28_run0 :=
  box11138_1_gram28_run0_eq

def box11138_1_gram28 : Tree 12 := .close 1 0x3041
private theorem box11138_1_gram28_checked : box11138_1_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_1_gram28_run (by decide +kernel)

def box11138_1_gram0 : Tree 12 := .split 0 0x0 3 4 (99146760894470) box11138_1_gram1 box11138_1_gram28
private theorem box11138_1_gram0_checked : box11138_1_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_1_start = true :=
  Tree.checkToFrom_split_eq box11138_1_gram0_run box11138_1_gram0_left_eq box11138_1_gram0_right_eq box11138_1_gram1_checked box11138_1_gram28_checked

def box11138_1 : CoherenceTree 12 := .box box11138_1_gram0

theorem box11138_1_checked : box11138_1.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box11138_1_gram0)
    box11138_1_start_eq box11138_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
