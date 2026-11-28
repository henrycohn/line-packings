module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box11138_2_start : Option (Grid 12) := box11138_2_startRows.map Grid.ofRows
private theorem box11138_2_start_eq : (some (angleStart row11138Pattern row11138Cuts (204526754952379, 204896190859312))) = box11138_2_start := by decide +kernel

private def box11138_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_start.bind (run row11138Orientation.signs 1 0x7261))).map Grid.toRows)
private def box11138_2_gram0_run0 : Option (Grid 12) := box11138_2_gram0_run0Rows.map Grid.ofRows
private theorem box11138_2_gram0_run0_eq : (box11138_2_start.bind (run row11138Orientation.signs 1 0x7261)) = box11138_2_gram0_run0 := by decide +kernel

private theorem box11138_2_gram0_run : box11138_2_start.bind (run row11138Orientation.signs 1 0x7261) = box11138_2_gram0_run0 :=
  box11138_2_gram0_run0_eq

private def box11138_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram0_run0 0 0 3 4 (99661251729819) false).map Grid.toRows)
private def box11138_2_gram0_left : Option (Grid 12) := box11138_2_gram0_leftRows.map Grid.ofRows
private theorem box11138_2_gram0_left_eq : splitChild? row11138Orientation.signs box11138_2_gram0_run0 0 0 3 4 (99661251729819) false = box11138_2_gram0_left := by decide +kernel

private def box11138_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram0_run0 0 0 3 4 (99661251729819) true).map Grid.toRows)
private def box11138_2_gram0_right : Option (Grid 12) := box11138_2_gram0_rightRows.map Grid.ofRows
private theorem box11138_2_gram0_right_eq : splitChild? row11138Orientation.signs box11138_2_gram0_run0 0 0 3 4 (99661251729819) true = box11138_2_gram0_right := by decide +kernel

private def box11138_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_2_gram1_run0 : Option (Grid 12) := box11138_2_gram1_run0Rows.map Grid.ofRows
private theorem box11138_2_gram1_run0_eq : (box11138_2_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_2_gram1_run0 := by decide +kernel

private theorem box11138_2_gram1_run : box11138_2_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_2_gram1_run0 :=
  box11138_2_gram1_run0_eq

private def box11138_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram1_run0 0 0 4 7 (-123574500143394) false).map Grid.toRows)
private def box11138_2_gram1_left : Option (Grid 12) := box11138_2_gram1_leftRows.map Grid.ofRows
private theorem box11138_2_gram1_left_eq : splitChild? row11138Orientation.signs box11138_2_gram1_run0 0 0 4 7 (-123574500143394) false = box11138_2_gram1_left := by decide +kernel

private def box11138_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram1_run0 0 0 4 7 (-123574500143394) true).map Grid.toRows)
private def box11138_2_gram1_right : Option (Grid 12) := box11138_2_gram1_rightRows.map Grid.ofRows
private theorem box11138_2_gram1_right_eq : splitChild? row11138Orientation.signs box11138_2_gram1_run0 0 0 4 7 (-123574500143394) true = box11138_2_gram1_right := by decide +kernel

private theorem box11138_2_gram2_run : box11138_2_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_2_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_2_gram1_left

private def box11138_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram1_left 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11138_2_gram2_left : Option (Grid 12) := box11138_2_gram2_leftRows.map Grid.ofRows
private theorem box11138_2_gram2_left_eq : splitChild? row11138Orientation.signs box11138_2_gram1_left 0 0 3 4 (57707390826852) false = box11138_2_gram2_left := by decide +kernel

private def box11138_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram1_left 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11138_2_gram2_right : Option (Grid 12) := box11138_2_gram2_rightRows.map Grid.ofRows
private theorem box11138_2_gram2_right_eq : splitChild? row11138Orientation.signs box11138_2_gram1_left 0 0 3 4 (57707390826852) true = box11138_2_gram2_right := by decide +kernel

private def box11138_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031))).map Grid.toRows)
private def box11138_2_gram3_run0 : Option (Grid 12) := box11138_2_gram3_run0Rows.map Grid.ofRows
private theorem box11138_2_gram3_run0_eq : (box11138_2_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031)) = box11138_2_gram3_run0 := by decide +kernel

private theorem box11138_2_gram3_run : box11138_2_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031) = box11138_2_gram3_run0 :=
  box11138_2_gram3_run0_eq

private def box11138_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram3_run0 0 0 4 7 (-164235345501353) false).map Grid.toRows)
private def box11138_2_gram3_left : Option (Grid 12) := box11138_2_gram3_leftRows.map Grid.ofRows
private theorem box11138_2_gram3_left_eq : splitChild? row11138Orientation.signs box11138_2_gram3_run0 0 0 4 7 (-164235345501353) false = box11138_2_gram3_left := by decide +kernel

private def box11138_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram3_run0 0 0 4 7 (-164235345501353) true).map Grid.toRows)
private def box11138_2_gram3_right : Option (Grid 12) := box11138_2_gram3_rightRows.map Grid.ofRows
private theorem box11138_2_gram3_right_eq : splitChild? row11138Orientation.signs box11138_2_gram3_run0 0 0 4 7 (-164235345501353) true = box11138_2_gram3_right := by decide +kernel

private def box11138_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram3_left.bind (run row11138Orientation.signs 1 0xa697))).map Grid.toRows)
private def box11138_2_gram4_run0 : Option (Grid 12) := box11138_2_gram4_run0Rows.map Grid.ofRows
private theorem box11138_2_gram4_run0_eq : (box11138_2_gram3_left.bind (run row11138Orientation.signs 1 0xa697)) = box11138_2_gram4_run0 := by decide +kernel

private theorem box11138_2_gram4_run : box11138_2_gram3_left.bind (run row11138Orientation.signs 1 0xa697) = box11138_2_gram4_run0 :=
  box11138_2_gram4_run0_eq

private def box11138_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram4_run0 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11138_2_gram4_left : Option (Grid 12) := box11138_2_gram4_leftRows.map Grid.ofRows
private theorem box11138_2_gram4_left_eq : splitChild? row11138Orientation.signs box11138_2_gram4_run0 0 0 3 4 (36730460375369) false = box11138_2_gram4_left := by decide +kernel

private def box11138_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram4_run0 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11138_2_gram4_right : Option (Grid 12) := box11138_2_gram4_rightRows.map Grid.ofRows
private theorem box11138_2_gram4_right_eq : splitChild? row11138Orientation.signs box11138_2_gram4_run0 0 0 3 4 (36730460375369) true = box11138_2_gram4_right := by decide +kernel

private def box11138_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031))).map Grid.toRows)
private def box11138_2_gram5_run0 : Option (Grid 12) := box11138_2_gram5_run0Rows.map Grid.ofRows
private theorem box11138_2_gram5_run0_eq : (box11138_2_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031)) = box11138_2_gram5_run0 := by decide +kernel

private theorem box11138_2_gram5_run : box11138_2_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031) = box11138_2_gram5_run0 :=
  box11138_2_gram5_run0_eq

private def box11138_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram5_run0 0 0 4 7 (-184565768180333) false).map Grid.toRows)
private def box11138_2_gram5_left : Option (Grid 12) := box11138_2_gram5_leftRows.map Grid.ofRows
private theorem box11138_2_gram5_left_eq : splitChild? row11138Orientation.signs box11138_2_gram5_run0 0 0 4 7 (-184565768180333) false = box11138_2_gram5_left := by decide +kernel

private def box11138_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram5_run0 0 0 4 7 (-184565768180333) true).map Grid.toRows)
private def box11138_2_gram5_right : Option (Grid 12) := box11138_2_gram5_rightRows.map Grid.ofRows
private theorem box11138_2_gram5_right_eq : splitChild? row11138Orientation.signs box11138_2_gram5_run0 0 0 4 7 (-184565768180333) true = box11138_2_gram5_right := by decide +kernel

private def box11138_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_2_gram6_run0 : Option (Grid 12) := box11138_2_gram6_run0Rows.map Grid.ofRows
private theorem box11138_2_gram6_run0_eq : (box11138_2_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_2_gram6_run0 := by decide +kernel

private theorem box11138_2_gram6_run : box11138_2_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_2_gram6_run0 :=
  box11138_2_gram6_run0_eq

def box11138_2_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_2_gram6_checked : box11138_2_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_2_gram6_run (by decide +kernel)

private def box11138_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram5_right.bind (run row11138Orientation.signs 32 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5b384ba93b493b243b342b398b2a59364ba93b493b243b39863849364b49384b9b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764))).map Grid.toRows)
private def box11138_2_gram7_run0 : Option (Grid 12) := box11138_2_gram7_run0Rows.map Grid.ofRows
private theorem box11138_2_gram7_run0_eq : (box11138_2_gram5_right.bind (run row11138Orientation.signs 32 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5b384ba93b493b243b342b398b2a59364ba93b493b243b39863849364b49384b9b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764)) = box11138_2_gram7_run0 := by decide +kernel

private def box11138_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram7_run0.bind (run row11138Orientation.signs 20 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5))).map Grid.toRows)
private def box11138_2_gram7_run32 : Option (Grid 12) := box11138_2_gram7_run32Rows.map Grid.ofRows
private theorem box11138_2_gram7_run32_eq : (box11138_2_gram7_run0.bind (run row11138Orientation.signs 20 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5)) = box11138_2_gram7_run32 := by decide +kernel

private theorem box11138_2_gram7_run : box11138_2_gram5_right.bind (run row11138Orientation.signs 52 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5b384ba93b493b243b342b398b2a59364ba93b493b243b39863849364b49384b9b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764) = box11138_2_gram7_run32 :=
  run_from_eq row11138Orientation.signs 32 20 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5b384ba93b493b243b342b398b2a59364ba93b493b243b39863849364b49384b9b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764 box11138_2_gram7_run0_eq (box11138_2_gram7_run32_eq)

def box11138_2_gram7 : Tree 12 := .close 52 0xb194b1849174b493b4838143b34284b993b8b2a5ba93b493b483b342b2a5b384ba93b493b342b2a5b384ba93b493b243b342b398b2a59364ba93b493b243b39863849364b49384b9b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764
private theorem box11138_2_gram7_checked : box11138_2_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram5_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram7_run (by decide +kernel)

def box11138_2_gram5 : Tree 12 := .split 4 0xa243324084734031 4 7 (-184565768180333) box11138_2_gram6 box11138_2_gram7
private theorem box11138_2_gram5_checked : box11138_2_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram5_run box11138_2_gram5_left_eq box11138_2_gram5_right_eq box11138_2_gram6_checked box11138_2_gram7_checked

private def box11138_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram4_right.bind (run row11138Orientation.signs 32 0xb2a5b284ba93b4934263b2438243b34284b9b498b39898a784a763a782a5a974a674a37493746374986497649364a2738273a843a2433240743084b998a763a785b4a674a86497647483847370434031))).map Grid.toRows)
private def box11138_2_gram8_run0 : Option (Grid 12) := box11138_2_gram8_run0Rows.map Grid.ofRows
private theorem box11138_2_gram8_run0_eq : (box11138_2_gram4_right.bind (run row11138Orientation.signs 32 0xb2a5b284ba93b4934263b2438243b34284b9b498b39898a784a763a782a5a974a674a37493746374986497649364a2738273a843a2433240743084b998a763a785b4a674a86497647483847370434031)) = box11138_2_gram8_run0 := by decide +kernel

private def box11138_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram8_run0.bind (run row11138Orientation.signs 8 0xb2a5b284ba93b4934263b2438243b342))).map Grid.toRows)
private def box11138_2_gram8_run32 : Option (Grid 12) := box11138_2_gram8_run32Rows.map Grid.ofRows
private theorem box11138_2_gram8_run32_eq : (box11138_2_gram8_run0.bind (run row11138Orientation.signs 8 0xb2a5b284ba93b4934263b2438243b342)) = box11138_2_gram8_run32 := by decide +kernel

private theorem box11138_2_gram8_run : box11138_2_gram4_right.bind (run row11138Orientation.signs 40 0xb2a5b284ba93b4934263b2438243b34284b9b498b39898a784a763a782a5a974a674a37493746374986497649364a2738273a843a2433240743084b998a763a785b4a674a86497647483847370434031) = box11138_2_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 8 0xb2a5b284ba93b4934263b2438243b34284b9b498b39898a784a763a782a5a974a674a37493746374986497649364a2738273a843a2433240743084b998a763a785b4a674a86497647483847370434031 box11138_2_gram8_run0_eq (box11138_2_gram8_run32_eq)

def box11138_2_gram8 : Tree 12 := .close 40 0xb2a5b284ba93b4934263b2438243b34284b9b498b39898a784a763a782a5a974a674a37493746374986497649364a2738273a843a2433240743084b998a763a785b4a674a86497647483847370434031
private theorem box11138_2_gram8_checked : box11138_2_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram8_run (by decide +kernel)

def box11138_2_gram4 : Tree 12 := .split 1 0xa697 3 4 (36730460375369) box11138_2_gram5 box11138_2_gram8
private theorem box11138_2_gram4_checked : box11138_2_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram4_run box11138_2_gram4_left_eq box11138_2_gram4_right_eq box11138_2_gram5_checked box11138_2_gram8_checked

private def box11138_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram3_right.bind (run row11138Orientation.signs 4 0xa964a697a6749764))).map Grid.toRows)
private def box11138_2_gram9_run0 : Option (Grid 12) := box11138_2_gram9_run0Rows.map Grid.ofRows
private theorem box11138_2_gram9_run0_eq : (box11138_2_gram3_right.bind (run row11138Orientation.signs 4 0xa964a697a6749764)) = box11138_2_gram9_run0 := by decide +kernel

private theorem box11138_2_gram9_run : box11138_2_gram3_right.bind (run row11138Orientation.signs 4 0xa964a697a6749764) = box11138_2_gram9_run0 :=
  box11138_2_gram9_run0_eq

private def box11138_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram9_run0 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11138_2_gram9_left : Option (Grid 12) := box11138_2_gram9_leftRows.map Grid.ofRows
private theorem box11138_2_gram9_left_eq : splitChild? row11138Orientation.signs box11138_2_gram9_run0 0 0 3 4 (36730460375369) false = box11138_2_gram9_left := by decide +kernel

private def box11138_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram9_run0 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11138_2_gram9_right : Option (Grid 12) := box11138_2_gram9_rightRows.map Grid.ofRows
private theorem box11138_2_gram9_right_eq : splitChild? row11138Orientation.signs box11138_2_gram9_run0 0 0 3 4 (36730460375369) true = box11138_2_gram9_right := by decide +kernel

private def box11138_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram9_left.bind (run row11138Orientation.signs 5 0x827372a3a24332404031))).map Grid.toRows)
private def box11138_2_gram10_run0 : Option (Grid 12) := box11138_2_gram10_run0Rows.map Grid.ofRows
private theorem box11138_2_gram10_run0_eq : (box11138_2_gram9_left.bind (run row11138Orientation.signs 5 0x827372a3a24332404031)) = box11138_2_gram10_run0 := by decide +kernel

private theorem box11138_2_gram10_run : box11138_2_gram9_left.bind (run row11138Orientation.signs 5 0x827372a3a24332404031) = box11138_2_gram10_run0 :=
  box11138_2_gram10_run0_eq

private def box11138_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram10_run0 0 0 4 7 (-143904922822374) false).map Grid.toRows)
private def box11138_2_gram10_left : Option (Grid 12) := box11138_2_gram10_leftRows.map Grid.ofRows
private theorem box11138_2_gram10_left_eq : splitChild? row11138Orientation.signs box11138_2_gram10_run0 0 0 4 7 (-143904922822374) false = box11138_2_gram10_left := by decide +kernel

private def box11138_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram10_run0 0 0 4 7 (-143904922822374) true).map Grid.toRows)
private def box11138_2_gram10_right : Option (Grid 12) := box11138_2_gram10_rightRows.map Grid.ofRows
private theorem box11138_2_gram10_right_eq : splitChild? row11138Orientation.signs box11138_2_gram10_run0 0 0 4 7 (-143904922822374) true = box11138_2_gram10_right := by decide +kernel

private def box11138_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram10_left.bind (run row11138Orientation.signs 28 0x84b998a7a84384b998a7a84384a7a84384a7a872824384a7a872824384a7a872824384a7a872b4a9a964824384a7a87663a4a67497648473))).map Grid.toRows)
private def box11138_2_gram11_run0 : Option (Grid 12) := box11138_2_gram11_run0Rows.map Grid.ofRows
private theorem box11138_2_gram11_run0_eq : (box11138_2_gram10_left.bind (run row11138Orientation.signs 28 0x84b998a7a84384b998a7a84384a7a84384a7a872824384a7a872824384a7a872824384a7a872b4a9a964824384a7a87663a4a67497648473)) = box11138_2_gram11_run0 := by decide +kernel

private theorem box11138_2_gram11_run : box11138_2_gram10_left.bind (run row11138Orientation.signs 28 0x84b998a7a84384b998a7a84384a7a84384a7a872824384a7a872824384a7a872824384a7a872b4a9a964824384a7a87663a4a67497648473) = box11138_2_gram11_run0 :=
  box11138_2_gram11_run0_eq

private def box11138_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram11_run0 0 0 3 4 (26241995149627) false).map Grid.toRows)
private def box11138_2_gram11_left : Option (Grid 12) := box11138_2_gram11_leftRows.map Grid.ofRows
private theorem box11138_2_gram11_left_eq : splitChild? row11138Orientation.signs box11138_2_gram11_run0 0 0 3 4 (26241995149627) false = box11138_2_gram11_left := by decide +kernel

private def box11138_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram11_run0 0 0 3 4 (26241995149627) true).map Grid.toRows)
private def box11138_2_gram11_right : Option (Grid 12) := box11138_2_gram11_rightRows.map Grid.ofRows
private theorem box11138_2_gram11_right_eq : splitChild? row11138Orientation.signs box11138_2_gram11_run0 0 0 3 4 (26241995149627) true = box11138_2_gram11_right := by decide +kernel

private def box11138_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram11_left.bind (run row11138Orientation.signs 11 0xb243b398936498a76374a84382433240638484734031))).map Grid.toRows)
private def box11138_2_gram12_run0 : Option (Grid 12) := box11138_2_gram12_run0Rows.map Grid.ofRows
private theorem box11138_2_gram12_run0_eq : (box11138_2_gram11_left.bind (run row11138Orientation.signs 11 0xb243b398936498a76374a84382433240638484734031)) = box11138_2_gram12_run0 := by decide +kernel

private theorem box11138_2_gram12_run : box11138_2_gram11_left.bind (run row11138Orientation.signs 11 0xb243b398936498a76374a84382433240638484734031) = box11138_2_gram12_run0 :=
  box11138_2_gram12_run0_eq

private def box11138_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram12_run0 0 0 4 7 (-154070134161864) false).map Grid.toRows)
private def box11138_2_gram12_left : Option (Grid 12) := box11138_2_gram12_leftRows.map Grid.ofRows
private theorem box11138_2_gram12_left_eq : splitChild? row11138Orientation.signs box11138_2_gram12_run0 0 0 4 7 (-154070134161864) false = box11138_2_gram12_left := by decide +kernel

private def box11138_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram12_run0 0 0 4 7 (-154070134161864) true).map Grid.toRows)
private def box11138_2_gram12_right : Option (Grid 12) := box11138_2_gram12_rightRows.map Grid.ofRows
private theorem box11138_2_gram12_right_eq : splitChild? row11138Orientation.signs box11138_2_gram12_run0 0 0 4 7 (-154070134161864) true = box11138_2_gram12_right := by decide +kernel

private def box11138_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram12_left.bind (run row11138Orientation.signs 8 0xb394b384b493b4829374976482648473))).map Grid.toRows)
private def box11138_2_gram13_run0 : Option (Grid 12) := box11138_2_gram13_run0Rows.map Grid.ofRows
private theorem box11138_2_gram13_run0_eq : (box11138_2_gram12_left.bind (run row11138Orientation.signs 8 0xb394b384b493b4829374976482648473)) = box11138_2_gram13_run0 := by decide +kernel

private theorem box11138_2_gram13_run : box11138_2_gram12_left.bind (run row11138Orientation.signs 8 0xb394b384b493b4829374976482648473) = box11138_2_gram13_run0 :=
  box11138_2_gram13_run0_eq

def box11138_2_gram13 : Tree 12 := .close 8 0xb394b384b493b4829374976482648473
private theorem box11138_2_gram13_checked : box11138_2_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box11138_2_gram13_run (by decide +kernel)

private def box11138_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram12_right.bind (run row11138Orientation.signs 13 0x6342324042b8b49898a742863284a9746374a864976482648473))).map Grid.toRows)
private def box11138_2_gram14_run0 : Option (Grid 12) := box11138_2_gram14_run0Rows.map Grid.ofRows
private theorem box11138_2_gram14_run0_eq : (box11138_2_gram12_right.bind (run row11138Orientation.signs 13 0x6342324042b8b49898a742863284a9746374a864976482648473)) = box11138_2_gram14_run0 := by decide +kernel

private theorem box11138_2_gram14_run : box11138_2_gram12_right.bind (run row11138Orientation.signs 13 0x6342324042b8b49898a742863284a9746374a864976482648473) = box11138_2_gram14_run0 :=
  box11138_2_gram14_run0_eq

def box11138_2_gram14 : Tree 12 := .close 13 0x6342324042b8b49898a742863284a9746374a864976482648473
private theorem box11138_2_gram14_checked : box11138_2_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram12_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram14_run (by decide +kernel)

def box11138_2_gram12 : Tree 12 := .split 11 0xb243b398936498a76374a84382433240638484734031 4 7 (-154070134161864) box11138_2_gram13 box11138_2_gram14
private theorem box11138_2_gram12_checked : box11138_2_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram12_run box11138_2_gram12_left_eq box11138_2_gram12_right_eq box11138_2_gram13_checked box11138_2_gram14_checked

private def box11138_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram11_right.bind (run row11138Orientation.signs 32 0x42b3b4939372b342b4324280842084b982b9b39898a79286b2a5936472a3a843b243a243824380438462634282618240324084b9b39898a7937493648473a84380434031))).map Grid.toRows)
private def box11138_2_gram15_run0 : Option (Grid 12) := box11138_2_gram15_run0Rows.map Grid.ofRows
private theorem box11138_2_gram15_run0_eq : (box11138_2_gram11_right.bind (run row11138Orientation.signs 32 0x42b3b4939372b342b4324280842084b982b9b39898a79286b2a5936472a3a843b243a243824380438462634282618240324084b9b39898a7937493648473a84380434031)) = box11138_2_gram15_run0 := by decide +kernel

private def box11138_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram15_run0.bind (run row11138Orientation.signs 2 0x42b3b493))).map Grid.toRows)
private def box11138_2_gram15_run32 : Option (Grid 12) := box11138_2_gram15_run32Rows.map Grid.ofRows
private theorem box11138_2_gram15_run32_eq : (box11138_2_gram15_run0.bind (run row11138Orientation.signs 2 0x42b3b493)) = box11138_2_gram15_run32 := by decide +kernel

private theorem box11138_2_gram15_run : box11138_2_gram11_right.bind (run row11138Orientation.signs 34 0x42b3b4939372b342b4324280842084b982b9b39898a79286b2a5936472a3a843b243a243824380438462634282618240324084b9b39898a7937493648473a84380434031) = box11138_2_gram15_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0x42b3b4939372b342b4324280842084b982b9b39898a79286b2a5936472a3a843b243a243824380438462634282618240324084b9b39898a7937493648473a84380434031 box11138_2_gram15_run0_eq (box11138_2_gram15_run32_eq)

def box11138_2_gram15 : Tree 12 := .close 34 0x42b3b4939372b342b4324280842084b982b9b39898a79286b2a5936472a3a843b243a243824380438462634282618240324084b9b39898a7937493648473a84380434031
private theorem box11138_2_gram15_checked : box11138_2_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram15_run (by decide +kernel)

def box11138_2_gram11 : Tree 12 := .split 28 0x84b998a7a84384b998a7a84384a7a84384a7a872824384a7a872824384a7a872824384a7a872b4a9a964824384a7a87663a4a67497648473 3 4 (26241995149627) box11138_2_gram12 box11138_2_gram15
private theorem box11138_2_gram11_checked : box11138_2_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram11_run box11138_2_gram11_left_eq box11138_2_gram11_right_eq box11138_2_gram12_checked box11138_2_gram15_checked

private def box11138_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram10_right.bind (run row11138Orientation.signs 21 0xb2a5b2848264ba93b493847382739372b39872a384939873a243a397937493646374a96463a4a6749764))).map Grid.toRows)
private def box11138_2_gram16_run0 : Option (Grid 12) := box11138_2_gram16_run0Rows.map Grid.ofRows
private theorem box11138_2_gram16_run0_eq : (box11138_2_gram10_right.bind (run row11138Orientation.signs 21 0xb2a5b2848264ba93b493847382739372b39872a384939873a243a397937493646374a96463a4a6749764)) = box11138_2_gram16_run0 := by decide +kernel

private theorem box11138_2_gram16_run : box11138_2_gram10_right.bind (run row11138Orientation.signs 21 0xb2a5b2848264ba93b493847382739372b39872a384939873a243a397937493646374a96463a4a6749764) = box11138_2_gram16_run0 :=
  box11138_2_gram16_run0_eq

def box11138_2_gram16 : Tree 12 := .close 21 0xb2a5b2848264ba93b493847382739372b39872a384939873a243a397937493646374a96463a4a6749764
private theorem box11138_2_gram16_checked : box11138_2_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram16_run (by decide +kernel)

def box11138_2_gram10 : Tree 12 := .split 5 0x827372a3a24332404031 4 7 (-143904922822374) box11138_2_gram11 box11138_2_gram16
private theorem box11138_2_gram10_checked : box11138_2_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram10_run box11138_2_gram10_left_eq box11138_2_gram10_right_eq box11138_2_gram11_checked box11138_2_gram16_checked

private def box11138_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram9_right.bind (run row11138Orientation.signs 32 0x8462824084b942a5b4825482843282a58540846282a58540a87284628243804354a084b998a750a2a872a27382738243726184a78273a863a243214363423240a0434031))).map Grid.toRows)
private def box11138_2_gram17_run0 : Option (Grid 12) := box11138_2_gram17_run0Rows.map Grid.ofRows
private theorem box11138_2_gram17_run0_eq : (box11138_2_gram9_right.bind (run row11138Orientation.signs 32 0x8462824084b942a5b4825482843282a58540846282a58540a87284628243804354a084b998a750a2a872a27382738243726184a78273a863a243214363423240a0434031)) = box11138_2_gram17_run0 := by decide +kernel

private def box11138_2_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram17_run0.bind (run row11138Orientation.signs 2 0x84628240))).map Grid.toRows)
private def box11138_2_gram17_run32 : Option (Grid 12) := box11138_2_gram17_run32Rows.map Grid.ofRows
private theorem box11138_2_gram17_run32_eq : (box11138_2_gram17_run0.bind (run row11138Orientation.signs 2 0x84628240)) = box11138_2_gram17_run32 := by decide +kernel

private theorem box11138_2_gram17_run : box11138_2_gram9_right.bind (run row11138Orientation.signs 34 0x8462824084b942a5b4825482843282a58540846282a58540a87284628243804354a084b998a750a2a872a27382738243726184a78273a863a243214363423240a0434031) = box11138_2_gram17_run32 :=
  run_from_eq row11138Orientation.signs 32 2 0x8462824084b942a5b4825482843282a58540846282a58540a87284628243804354a084b998a750a2a872a27382738243726184a78273a863a243214363423240a0434031 box11138_2_gram17_run0_eq (box11138_2_gram17_run32_eq)

def box11138_2_gram17 : Tree 12 := .close 34 0x8462824084b942a5b4825482843282a58540846282a58540a87284628243804354a084b998a750a2a872a27382738243726184a78273a863a243214363423240a0434031
private theorem box11138_2_gram17_checked : box11138_2_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram17_run (by decide +kernel)

def box11138_2_gram9 : Tree 12 := .split 4 0xa964a697a6749764 3 4 (36730460375369) box11138_2_gram10 box11138_2_gram17
private theorem box11138_2_gram9_checked : box11138_2_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_2_gram9_run box11138_2_gram9_left_eq box11138_2_gram9_right_eq box11138_2_gram10_checked box11138_2_gram17_checked

def box11138_2_gram3 : Tree 12 := .split 4 0xa042a24332404031 4 7 (-164235345501353) box11138_2_gram4 box11138_2_gram9
private theorem box11138_2_gram3_checked : box11138_2_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram3_run box11138_2_gram3_left_eq box11138_2_gram3_right_eq box11138_2_gram4_checked box11138_2_gram9_checked

private def box11138_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram2_right.bind (run row11138Orientation.signs 2 0x84734031))).map Grid.toRows)
private def box11138_2_gram18_run0 : Option (Grid 12) := box11138_2_gram18_run0Rows.map Grid.ofRows
private theorem box11138_2_gram18_run0_eq : (box11138_2_gram2_right.bind (run row11138Orientation.signs 2 0x84734031)) = box11138_2_gram18_run0 := by decide +kernel

private theorem box11138_2_gram18_run : box11138_2_gram2_right.bind (run row11138Orientation.signs 2 0x84734031) = box11138_2_gram18_run0 :=
  box11138_2_gram18_run0_eq

private def box11138_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram18_run0 0 0 4 7 (-149047641502411) false).map Grid.toRows)
private def box11138_2_gram18_left : Option (Grid 12) := box11138_2_gram18_leftRows.map Grid.ofRows
private theorem box11138_2_gram18_left_eq : splitChild? row11138Orientation.signs box11138_2_gram18_run0 0 0 4 7 (-149047641502411) false = box11138_2_gram18_left := by decide +kernel

private def box11138_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram18_run0 0 0 4 7 (-149047641502411) true).map Grid.toRows)
private def box11138_2_gram18_right : Option (Grid 12) := box11138_2_gram18_rightRows.map Grid.ofRows
private theorem box11138_2_gram18_right_eq : splitChild? row11138Orientation.signs box11138_2_gram18_run0 0 0 4 7 (-149047641502411) true = box11138_2_gram18_right := by decide +kernel

private def box11138_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram18_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_2_gram19_run0 : Option (Grid 12) := box11138_2_gram19_run0Rows.map Grid.ofRows
private theorem box11138_2_gram19_run0_eq : (box11138_2_gram18_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_2_gram19_run0 := by decide +kernel

private theorem box11138_2_gram19_run : box11138_2_gram18_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_2_gram19_run0 :=
  box11138_2_gram19_run0_eq

def box11138_2_gram19 : Tree 12 := .close 1 0x7043
private theorem box11138_2_gram19_checked : box11138_2_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_2_gram19_run (by decide +kernel)

private def box11138_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram18_right.bind (run row11138Orientation.signs 20 0x84b9b48282408264b2438462824084b9b4a9b39898a793a7a9648273a86363423240a67493749764))).map Grid.toRows)
private def box11138_2_gram20_run0 : Option (Grid 12) := box11138_2_gram20_run0Rows.map Grid.ofRows
private theorem box11138_2_gram20_run0_eq : (box11138_2_gram18_right.bind (run row11138Orientation.signs 20 0x84b9b48282408264b2438462824084b9b4a9b39898a793a7a9648273a86363423240a67493749764)) = box11138_2_gram20_run0 := by decide +kernel

private theorem box11138_2_gram20_run : box11138_2_gram18_right.bind (run row11138Orientation.signs 20 0x84b9b48282408264b2438462824084b9b4a9b39898a793a7a9648273a86363423240a67493749764) = box11138_2_gram20_run0 :=
  box11138_2_gram20_run0_eq

def box11138_2_gram20 : Tree 12 := .close 20 0x84b9b48282408264b2438462824084b9b4a9b39898a793a7a9648273a86363423240a67493749764
private theorem box11138_2_gram20_checked : box11138_2_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram20_run (by decide +kernel)

def box11138_2_gram18 : Tree 12 := .split 2 0x84734031 4 7 (-149047641502411) box11138_2_gram19 box11138_2_gram20
private theorem box11138_2_gram18_checked : box11138_2_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_2_gram18_run box11138_2_gram18_left_eq box11138_2_gram18_right_eq box11138_2_gram19_checked box11138_2_gram20_checked

def box11138_2_gram2 : Tree 12 := .split 0 0x0 3 4 (57707390826852) box11138_2_gram3 box11138_2_gram18
private theorem box11138_2_gram2_checked : box11138_2_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram2_run box11138_2_gram2_left_eq box11138_2_gram2_right_eq box11138_2_gram3_checked box11138_2_gram18_checked

private theorem box11138_2_gram21_run : box11138_2_gram1_right.bind (run row11138Orientation.signs 0 0x0) = box11138_2_gram1_right :=
  run_from_zero row11138Orientation.signs 0 box11138_2_gram1_right

private def box11138_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram1_right 0 0 3 4 (57707390826852) false).map Grid.toRows)
private def box11138_2_gram21_left : Option (Grid 12) := box11138_2_gram21_leftRows.map Grid.ofRows
private theorem box11138_2_gram21_left_eq : splitChild? row11138Orientation.signs box11138_2_gram1_right 0 0 3 4 (57707390826852) false = box11138_2_gram21_left := by decide +kernel

private def box11138_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram1_right 0 0 3 4 (57707390826852) true).map Grid.toRows)
private def box11138_2_gram21_right : Option (Grid 12) := box11138_2_gram21_rightRows.map Grid.ofRows
private theorem box11138_2_gram21_right_eq : splitChild? row11138Orientation.signs box11138_2_gram1_right 0 0 3 4 (57707390826852) true = box11138_2_gram21_right := by decide +kernel

private def box11138_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram21_left.bind (run row11138Orientation.signs 3 0xa24332404031))).map Grid.toRows)
private def box11138_2_gram22_run0 : Option (Grid 12) := box11138_2_gram22_run0Rows.map Grid.ofRows
private theorem box11138_2_gram22_run0_eq : (box11138_2_gram21_left.bind (run row11138Orientation.signs 3 0xa24332404031)) = box11138_2_gram22_run0 := by decide +kernel

private theorem box11138_2_gram22_run : box11138_2_gram21_left.bind (run row11138Orientation.signs 3 0xa24332404031) = box11138_2_gram22_run0 :=
  box11138_2_gram22_run0_eq

private def box11138_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram22_run0 0 0 4 7 (-82913654785435) false).map Grid.toRows)
private def box11138_2_gram22_left : Option (Grid 12) := box11138_2_gram22_leftRows.map Grid.ofRows
private theorem box11138_2_gram22_left_eq : splitChild? row11138Orientation.signs box11138_2_gram22_run0 0 0 4 7 (-82913654785435) false = box11138_2_gram22_left := by decide +kernel

private def box11138_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram22_run0 0 0 4 7 (-82913654785435) true).map Grid.toRows)
private def box11138_2_gram22_right : Option (Grid 12) := box11138_2_gram22_rightRows.map Grid.ofRows
private theorem box11138_2_gram22_right_eq : splitChild? row11138Orientation.signs box11138_2_gram22_run0 0 0 4 7 (-82913654785435) true = box11138_2_gram22_right := by decide +kernel

private def box11138_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram22_left.bind (run row11138Orientation.signs 2 0xa6747264))).map Grid.toRows)
private def box11138_2_gram23_run0 : Option (Grid 12) := box11138_2_gram23_run0Rows.map Grid.ofRows
private theorem box11138_2_gram23_run0_eq : (box11138_2_gram22_left.bind (run row11138Orientation.signs 2 0xa6747264)) = box11138_2_gram23_run0 := by decide +kernel

private theorem box11138_2_gram23_run : box11138_2_gram22_left.bind (run row11138Orientation.signs 2 0xa6747264) = box11138_2_gram23_run0 :=
  box11138_2_gram23_run0_eq

private def box11138_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram23_run0 0 0 3 4 (36730460375369) false).map Grid.toRows)
private def box11138_2_gram23_left : Option (Grid 12) := box11138_2_gram23_leftRows.map Grid.ofRows
private theorem box11138_2_gram23_left_eq : splitChild? row11138Orientation.signs box11138_2_gram23_run0 0 0 3 4 (36730460375369) false = box11138_2_gram23_left := by decide +kernel

private def box11138_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram23_run0 0 0 3 4 (36730460375369) true).map Grid.toRows)
private def box11138_2_gram23_right : Option (Grid 12) := box11138_2_gram23_rightRows.map Grid.ofRows
private theorem box11138_2_gram23_right_eq : splitChild? row11138Orientation.signs box11138_2_gram23_run0 0 0 3 4 (36730460375369) true = box11138_2_gram23_right := by decide +kernel

private def box11138_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram23_left.bind (run row11138Orientation.signs 3 0x327663a47243))).map Grid.toRows)
private def box11138_2_gram24_run0 : Option (Grid 12) := box11138_2_gram24_run0Rows.map Grid.ofRows
private theorem box11138_2_gram24_run0_eq : (box11138_2_gram23_left.bind (run row11138Orientation.signs 3 0x327663a47243)) = box11138_2_gram24_run0 := by decide +kernel

private theorem box11138_2_gram24_run : box11138_2_gram23_left.bind (run row11138Orientation.signs 3 0x327663a47243) = box11138_2_gram24_run0 :=
  box11138_2_gram24_run0_eq

def box11138_2_gram24 : Tree 12 := .close 3 0x327663a47243
private theorem box11138_2_gram24_checked : box11138_2_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box11138_2_gram24_run (by decide +kernel)

private def box11138_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram23_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031))).map Grid.toRows)
private def box11138_2_gram25_run0 : Option (Grid 12) := box11138_2_gram25_run0Rows.map Grid.ofRows
private theorem box11138_2_gram25_run0_eq : (box11138_2_gram23_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031)) = box11138_2_gram25_run0 := by decide +kernel

private theorem box11138_2_gram25_run : box11138_2_gram23_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031) = box11138_2_gram25_run0 :=
  box11138_2_gram25_run0_eq

def box11138_2_gram25 : Tree 12 := .close 8 0x207372437043324070a4a043a0424031
private theorem box11138_2_gram25_checked : box11138_2_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram25_run (by decide +kernel)

def box11138_2_gram23 : Tree 12 := .split 2 0xa6747264 3 4 (36730460375369) box11138_2_gram24 box11138_2_gram25
private theorem box11138_2_gram23_checked : box11138_2_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram23_run box11138_2_gram23_left_eq box11138_2_gram23_right_eq box11138_2_gram24_checked box11138_2_gram25_checked

private def box11138_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram22_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243))).map Grid.toRows)
private def box11138_2_gram26_run0 : Option (Grid 12) := box11138_2_gram26_run0Rows.map Grid.ofRows
private theorem box11138_2_gram26_run0_eq : (box11138_2_gram22_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243)) = box11138_2_gram26_run0 := by decide +kernel

private theorem box11138_2_gram26_run : box11138_2_gram22_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243) = box11138_2_gram26_run0 :=
  box11138_2_gram26_run0_eq

def box11138_2_gram26 : Tree 12 := .close 4 0x32a4a27432747243
private theorem box11138_2_gram26_checked : box11138_2_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram22_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram26_run (by decide +kernel)

def box11138_2_gram22 : Tree 12 := .split 3 0xa24332404031 4 7 (-82913654785435) box11138_2_gram23 box11138_2_gram26
private theorem box11138_2_gram22_checked : box11138_2_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram21_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram22_run box11138_2_gram22_left_eq box11138_2_gram22_right_eq box11138_2_gram23_checked box11138_2_gram26_checked

private def box11138_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram21_right.bind (run row11138Orientation.signs 32 0x3240213084a74276b25472a38273a863a24321438462634274326032824032404276726472a3a243846274328240324082304276927472a38273324084314031))).map Grid.toRows)
private def box11138_2_gram27_run0 : Option (Grid 12) := box11138_2_gram27_run0Rows.map Grid.ofRows
private theorem box11138_2_gram27_run0_eq : (box11138_2_gram21_right.bind (run row11138Orientation.signs 32 0x3240213084a74276b25472a38273a863a24321438462634274326032824032404276726472a3a243846274328240324082304276927472a38273324084314031)) = box11138_2_gram27_run0 := by decide +kernel

private theorem box11138_2_gram27_run : box11138_2_gram21_right.bind (run row11138Orientation.signs 32 0x3240213084a74276b25472a38273a863a24321438462634274326032824032404276726472a3a243846274328240324082304276927472a38273324084314031) = box11138_2_gram27_run0 :=
  box11138_2_gram27_run0_eq

private def box11138_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram27_run0 0 0 4 7 (-88849603700198) false).map Grid.toRows)
private def box11138_2_gram27_left : Option (Grid 12) := box11138_2_gram27_leftRows.map Grid.ofRows
private theorem box11138_2_gram27_left_eq : splitChild? row11138Orientation.signs box11138_2_gram27_run0 0 0 4 7 (-88849603700198) false = box11138_2_gram27_left := by decide +kernel

private def box11138_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram27_run0 0 0 4 7 (-88849603700198) true).map Grid.toRows)
private def box11138_2_gram27_right : Option (Grid 12) := box11138_2_gram27_rightRows.map Grid.ofRows
private theorem box11138_2_gram27_right_eq : splitChild? row11138Orientation.signs box11138_2_gram27_run0 0 0 4 7 (-88849603700198) true = box11138_2_gram27_right := by decide +kernel

private def box11138_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram27_left.bind (run row11138Orientation.signs 32 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a840824084b998a78462a840824084a7a87284628240b4a984a793a7a097a9648273a863a0438462936290627042a0419041824084a7a197a67491749764726484628240))).map Grid.toRows)
private def box11138_2_gram28_run0 : Option (Grid 12) := box11138_2_gram28_run0Rows.map Grid.ofRows
private theorem box11138_2_gram28_run0_eq : (box11138_2_gram27_left.bind (run row11138Orientation.signs 32 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a840824084b998a78462a840824084a7a87284628240b4a984a793a7a097a9648273a863a0438462936290627042a0419041824084a7a197a67491749764726484628240)) = box11138_2_gram28_run0 := by decide +kernel

private def box11138_2_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram28_run0.bind (run row11138Orientation.signs 32 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a8408240))).map Grid.toRows)
private def box11138_2_gram28_run32 : Option (Grid 12) := box11138_2_gram28_run32Rows.map Grid.ofRows
private theorem box11138_2_gram28_run32_eq : (box11138_2_gram28_run0.bind (run row11138Orientation.signs 32 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a8408240)) = box11138_2_gram28_run32 := by decide +kernel

private def box11138_2_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram28_run32.bind (run row11138Orientation.signs 9 0x84b998a78462a840824084b998a78462a840))).map Grid.toRows)
private def box11138_2_gram28_run64 : Option (Grid 12) := box11138_2_gram28_run64Rows.map Grid.ofRows
private theorem box11138_2_gram28_run64_eq : (box11138_2_gram28_run32.bind (run row11138Orientation.signs 9 0x84b998a78462a840824084b998a78462a840)) = box11138_2_gram28_run64 := by decide +kernel

private theorem box11138_2_gram28_run : box11138_2_gram27_left.bind (run row11138Orientation.signs 73 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a840824084b998a78462a840824084a7a87284628240b4a984a793a7a097a9648273a863a0438462936290627042a0419041824084a7a197a67491749764726484628240) = box11138_2_gram28_run64 :=
  run_from_eq row11138Orientation.signs 32 41 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a840824084b998a78462a840824084a7a87284628240b4a984a793a7a097a9648273a863a0438462936290627042a0419041824084a7a197a67491749764726484628240 box11138_2_gram28_run0_eq (run_from_eq row11138Orientation.signs 32 9 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a8408240 box11138_2_gram28_run32_eq (box11138_2_gram28_run64_eq))

private def box11138_2_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram28_run64 0 0 3 4 (78684321278335) false).map Grid.toRows)
private def box11138_2_gram28_left : Option (Grid 12) := box11138_2_gram28_leftRows.map Grid.ofRows
private theorem box11138_2_gram28_left_eq : splitChild? row11138Orientation.signs box11138_2_gram28_run64 0 0 3 4 (78684321278335) false = box11138_2_gram28_left := by decide +kernel

private def box11138_2_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_2_gram28_run64 0 0 3 4 (78684321278335) true).map Grid.toRows)
private def box11138_2_gram28_right : Option (Grid 12) := box11138_2_gram28_rightRows.map Grid.ofRows
private theorem box11138_2_gram28_right_eq : splitChild? row11138Orientation.signs box11138_2_gram28_run64 0 0 3 4 (78684321278335) true = box11138_2_gram28_right := by decide +kernel

private def box11138_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram28_left.bind (run row11138Orientation.signs 21 0x80738043704370427432324084b998a74276a96472a3a643a2437243b482846263424031a84082403240))).map Grid.toRows)
private def box11138_2_gram29_run0 : Option (Grid 12) := box11138_2_gram29_run0Rows.map Grid.ofRows
private theorem box11138_2_gram29_run0_eq : (box11138_2_gram28_left.bind (run row11138Orientation.signs 21 0x80738043704370427432324084b998a74276a96472a3a643a2437243b482846263424031a84082403240)) = box11138_2_gram29_run0 := by decide +kernel

private theorem box11138_2_gram29_run : box11138_2_gram28_left.bind (run row11138Orientation.signs 21 0x80738043704370427432324084b998a74276a96472a3a643a2437243b482846263424031a84082403240) = box11138_2_gram29_run0 :=
  box11138_2_gram29_run0_eq

def box11138_2_gram29 : Tree 12 := .close 21 0x80738043704370427432324084b998a74276a96472a3a643a2437243b482846263424031a84082403240
private theorem box11138_2_gram29_checked : box11138_2_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram28_left = true :=
  Tree.checkToFrom_close_eq box11138_2_gram29_run (by decide +kernel)

private def box11138_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram28_right.bind (run row11138Orientation.signs 29 0xb387b386b794b694b3946384b48284628642634242319340824032402130321084b998a7b2548273a8632143b482906263424231403182403240))).map Grid.toRows)
private def box11138_2_gram30_run0 : Option (Grid 12) := box11138_2_gram30_run0Rows.map Grid.ofRows
private theorem box11138_2_gram30_run0_eq : (box11138_2_gram28_right.bind (run row11138Orientation.signs 29 0xb387b386b794b694b3946384b48284628642634242319340824032402130321084b998a7b2548273a8632143b482906263424231403182403240)) = box11138_2_gram30_run0 := by decide +kernel

private theorem box11138_2_gram30_run : box11138_2_gram28_right.bind (run row11138Orientation.signs 29 0xb387b386b794b694b3946384b48284628642634242319340824032402130321084b998a7b2548273a8632143b482906263424231403182403240) = box11138_2_gram30_run0 :=
  box11138_2_gram30_run0_eq

def box11138_2_gram30 : Tree 12 := .close 29 0xb387b386b794b694b3946384b48284628642634242319340824032402130321084b998a7b2548273a8632143b482906263424231403182403240
private theorem box11138_2_gram30_checked : box11138_2_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram28_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram30_run (by decide +kernel)

def box11138_2_gram28 : Tree 12 := .split 73 0x84b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a78462a840824084b998a760848462a840824084b998a78462a840824084a7a87284628240b4a984a793a7a097a9648273a863a0438462936290627042a0419041824084a7a197a67491749764726484628240 3 4 (78684321278335) box11138_2_gram29 box11138_2_gram30
private theorem box11138_2_gram28_checked : box11138_2_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram28_run box11138_2_gram28_left_eq box11138_2_gram28_right_eq box11138_2_gram29_checked box11138_2_gram30_checked

private def box11138_2_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram27_right.bind (run row11138Orientation.signs 2 0x74627241))).map Grid.toRows)
private def box11138_2_gram31_run0 : Option (Grid 12) := box11138_2_gram31_run0Rows.map Grid.ofRows
private theorem box11138_2_gram31_run0_eq : (box11138_2_gram27_right.bind (run row11138Orientation.signs 2 0x74627241)) = box11138_2_gram31_run0 := by decide +kernel

private theorem box11138_2_gram31_run : box11138_2_gram27_right.bind (run row11138Orientation.signs 2 0x74627241) = box11138_2_gram31_run0 :=
  box11138_2_gram31_run0_eq

def box11138_2_gram31 : Tree 12 := .close 2 0x74627241
private theorem box11138_2_gram31_checked : box11138_2_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram31_run (by decide +kernel)

def box11138_2_gram27 : Tree 12 := .split 32 0x3240213084a74276b25472a38273a863a24321438462634274326032824032404276726472a3a243846274328240324082304276927472a38273324084314031 4 7 (-88849603700198) box11138_2_gram28 box11138_2_gram31
private theorem box11138_2_gram27_checked : box11138_2_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram21_right = true :=
  Tree.checkToFrom_split_eq box11138_2_gram27_run box11138_2_gram27_left_eq box11138_2_gram27_right_eq box11138_2_gram28_checked box11138_2_gram31_checked

def box11138_2_gram21 : Tree 12 := .split 0 0x0 3 4 (57707390826852) box11138_2_gram22 box11138_2_gram27
private theorem box11138_2_gram21_checked : box11138_2_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_2_gram21_run box11138_2_gram21_left_eq box11138_2_gram21_right_eq box11138_2_gram22_checked box11138_2_gram27_checked

def box11138_2_gram1 : Tree 12 := .split 1 0x3210 4 7 (-123574500143394) box11138_2_gram2 box11138_2_gram21
private theorem box11138_2_gram1_checked : box11138_2_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_2_gram1_run box11138_2_gram1_left_eq box11138_2_gram1_right_eq box11138_2_gram2_checked box11138_2_gram21_checked

private def box11138_2_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_2_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_2_gram32_run0 : Option (Grid 12) := box11138_2_gram32_run0Rows.map Grid.ofRows
private theorem box11138_2_gram32_run0_eq : (box11138_2_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_2_gram32_run0 := by decide +kernel

private theorem box11138_2_gram32_run : box11138_2_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_2_gram32_run0 :=
  box11138_2_gram32_run0_eq

def box11138_2_gram32 : Tree 12 := .close 1 0x3041
private theorem box11138_2_gram32_checked : box11138_2_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_2_gram32_run (by decide +kernel)

def box11138_2_gram0 : Tree 12 := .split 1 0x7261 3 4 (99661251729819) box11138_2_gram1 box11138_2_gram32
private theorem box11138_2_gram0_checked : box11138_2_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_2_start = true :=
  Tree.checkToFrom_split_eq box11138_2_gram0_run box11138_2_gram0_left_eq box11138_2_gram0_right_eq box11138_2_gram1_checked box11138_2_gram32_checked

def box11138_2 : CoherenceTree 12 := .box box11138_2_gram0

theorem box11138_2_checked : box11138_2.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box11138_2_gram0)
    box11138_2_start_eq box11138_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
