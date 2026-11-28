module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box11138_0_start : Option (Grid 12) := box11138_0_startRows.map Grid.ofRows
private theorem box11138_0_start_eq : (some (angleStart row11138Pattern row11138Cuts (203787883138514, 204157319045446))) = box11138_0_start := by decide +kernel

private theorem box11138_0_gram0_run : box11138_0_start.bind (run row11138Orientation.signs 0 0x0) = box11138_0_start :=
  run_from_zero row11138Orientation.signs 0 box11138_0_start

private def box11138_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_start 0 0 3 4 (98629372087334) false).map Grid.toRows)
private def box11138_0_gram0_left : Option (Grid 12) := box11138_0_gram0_leftRows.map Grid.ofRows
private theorem box11138_0_gram0_left_eq : splitChild? row11138Orientation.signs box11138_0_start 0 0 3 4 (98629372087334) false = box11138_0_gram0_left := by decide +kernel

private def box11138_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_start 0 0 3 4 (98629372087334) true).map Grid.toRows)
private def box11138_0_gram0_right : Option (Grid 12) := box11138_0_gram0_rightRows.map Grid.ofRows
private theorem box11138_0_gram0_right_eq : splitChild? row11138Orientation.signs box11138_0_start 0 0 3 4 (98629372087334) true = box11138_0_gram0_right := by decide +kernel

private def box11138_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_0_gram1_run0 : Option (Grid 12) := box11138_0_gram1_run0Rows.map Grid.ofRows
private theorem box11138_0_gram1_run0_eq : (box11138_0_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_0_gram1_run0 := by decide +kernel

private theorem box11138_0_gram1_run : box11138_0_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_0_gram1_run0 :=
  box11138_0_gram1_run0_eq

private def box11138_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram1_run0 0 0 4 7 (-122461523356815) false).map Grid.toRows)
private def box11138_0_gram1_left : Option (Grid 12) := box11138_0_gram1_leftRows.map Grid.ofRows
private theorem box11138_0_gram1_left_eq : splitChild? row11138Orientation.signs box11138_0_gram1_run0 0 0 4 7 (-122461523356815) false = box11138_0_gram1_left := by decide +kernel

private def box11138_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram1_run0 0 0 4 7 (-122461523356815) true).map Grid.toRows)
private def box11138_0_gram1_right : Option (Grid 12) := box11138_0_gram1_rightRows.map Grid.ofRows
private theorem box11138_0_gram1_right_eq : splitChild? row11138Orientation.signs box11138_0_gram1_run0 0 0 4 7 (-122461523356815) true = box11138_0_gram1_right := by decide +kernel

private theorem box11138_0_gram2_run : box11138_0_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_0_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_0_gram1_left

private def box11138_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram1_left 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11138_0_gram2_left : Option (Grid 12) := box11138_0_gram2_leftRows.map Grid.ofRows
private theorem box11138_0_gram2_left_eq : splitChild? row11138Orientation.signs box11138_0_gram1_left 0 0 3 4 (56119625080622) false = box11138_0_gram2_left := by decide +kernel

private def box11138_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram1_left 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11138_0_gram2_right : Option (Grid 12) := box11138_0_gram2_rightRows.map Grid.ofRows
private theorem box11138_0_gram2_right_eq : splitChild? row11138Orientation.signs box11138_0_gram1_left 0 0 3 4 (56119625080622) true = box11138_0_gram2_right := by decide +kernel

private def box11138_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031))).map Grid.toRows)
private def box11138_0_gram3_run0 : Option (Grid 12) := box11138_0_gram3_run0Rows.map Grid.ofRows
private theorem box11138_0_gram3_run0_eq : (box11138_0_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031)) = box11138_0_gram3_run0 := by decide +kernel

private theorem box11138_0_gram3_run : box11138_0_gram2_left.bind (run row11138Orientation.signs 4 0xa042a24332404031) = box11138_0_gram3_run0 :=
  box11138_0_gram3_run0_eq

private def box11138_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram3_run0 0 0 4 7 (-163309421201131) false).map Grid.toRows)
private def box11138_0_gram3_left : Option (Grid 12) := box11138_0_gram3_leftRows.map Grid.ofRows
private theorem box11138_0_gram3_left_eq : splitChild? row11138Orientation.signs box11138_0_gram3_run0 0 0 4 7 (-163309421201131) false = box11138_0_gram3_left := by decide +kernel

private def box11138_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram3_run0 0 0 4 7 (-163309421201131) true).map Grid.toRows)
private def box11138_0_gram3_right : Option (Grid 12) := box11138_0_gram3_rightRows.map Grid.ofRows
private theorem box11138_0_gram3_right_eq : splitChild? row11138Orientation.signs box11138_0_gram3_run0 0 0 4 7 (-163309421201131) true = box11138_0_gram3_right := by decide +kernel

private theorem box11138_0_gram4_run : box11138_0_gram3_left.bind (run row11138Orientation.signs 0 0x0) = box11138_0_gram3_left :=
  run_from_zero row11138Orientation.signs 0 box11138_0_gram3_left

private def box11138_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram3_left 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11138_0_gram4_left : Option (Grid 12) := box11138_0_gram4_leftRows.map Grid.ofRows
private theorem box11138_0_gram4_left_eq : splitChild? row11138Orientation.signs box11138_0_gram3_left 0 0 3 4 (34864751577266) false = box11138_0_gram4_left := by decide +kernel

private def box11138_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram3_left 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11138_0_gram4_right : Option (Grid 12) := box11138_0_gram4_rightRows.map Grid.ofRows
private theorem box11138_0_gram4_right_eq : splitChild? row11138Orientation.signs box11138_0_gram3_left 0 0 3 4 (34864751577266) true = box11138_0_gram4_right := by decide +kernel

private def box11138_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031))).map Grid.toRows)
private def box11138_0_gram5_run0 : Option (Grid 12) := box11138_0_gram5_run0Rows.map Grid.ofRows
private theorem box11138_0_gram5_run0_eq : (box11138_0_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031)) = box11138_0_gram5_run0 := by decide +kernel

private theorem box11138_0_gram5_run : box11138_0_gram4_left.bind (run row11138Orientation.signs 4 0xa243324084734031) = box11138_0_gram5_run0 :=
  box11138_0_gram5_run0_eq

private def box11138_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram5_run0 0 0 4 7 (-183733370123289) false).map Grid.toRows)
private def box11138_0_gram5_left : Option (Grid 12) := box11138_0_gram5_leftRows.map Grid.ofRows
private theorem box11138_0_gram5_left_eq : splitChild? row11138Orientation.signs box11138_0_gram5_run0 0 0 4 7 (-183733370123289) false = box11138_0_gram5_left := by decide +kernel

private def box11138_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram5_run0 0 0 4 7 (-183733370123289) true).map Grid.toRows)
private def box11138_0_gram5_right : Option (Grid 12) := box11138_0_gram5_rightRows.map Grid.ofRows
private theorem box11138_0_gram5_right_eq : splitChild? row11138Orientation.signs box11138_0_gram5_run0 0 0 4 7 (-183733370123289) true = box11138_0_gram5_right := by decide +kernel

private def box11138_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram5_left.bind (run row11138Orientation.signs 1 0x7641))).map Grid.toRows)
private def box11138_0_gram6_run0 : Option (Grid 12) := box11138_0_gram6_run0Rows.map Grid.ofRows
private theorem box11138_0_gram6_run0_eq : (box11138_0_gram5_left.bind (run row11138Orientation.signs 1 0x7641)) = box11138_0_gram6_run0 := by decide +kernel

private theorem box11138_0_gram6_run : box11138_0_gram5_left.bind (run row11138Orientation.signs 1 0x7641) = box11138_0_gram6_run0 :=
  box11138_0_gram6_run0_eq

def box11138_0_gram6 : Tree 12 := .close 1 0x7641
private theorem box11138_0_gram6_checked : box11138_0_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_0_gram6_run (by decide +kernel)

private def box11138_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram5_right.bind (run row11138Orientation.signs 30 0x63a993b863b8b694b394b483b342b2a5ba93b493b243b3989364b493b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764))).map Grid.toRows)
private def box11138_0_gram7_run0 : Option (Grid 12) := box11138_0_gram7_run0Rows.map Grid.ofRows
private theorem box11138_0_gram7_run0_eq : (box11138_0_gram5_right.bind (run row11138Orientation.signs 30 0x63a993b863b8b694b394b483b342b2a5ba93b493b243b3989364b493b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764)) = box11138_0_gram7_run0 := by decide +kernel

private theorem box11138_0_gram7_run : box11138_0_gram5_right.bind (run row11138Orientation.signs 30 0x63a993b863b8b694b394b483b342b2a5ba93b493b243b3989364b493b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764) = box11138_0_gram7_run0 :=
  box11138_0_gram7_run0_eq

def box11138_0_gram7 : Tree 12 := .close 30 0x63a993b863b8b694b394b483b342b2a5ba93b493b243b3989364b493b39898a76384a84384b998a7a9649364a84384a763a7a697a876a67493749764
private theorem box11138_0_gram7_checked : box11138_0_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram7_run (by decide +kernel)

def box11138_0_gram5 : Tree 12 := .split 4 0xa243324084734031 4 7 (-183733370123289) box11138_0_gram6 box11138_0_gram7
private theorem box11138_0_gram5_checked : box11138_0_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram5_run box11138_0_gram5_left_eq box11138_0_gram5_right_eq box11138_0_gram6_checked box11138_0_gram7_checked

private def box11138_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram4_right.bind (run row11138Orientation.signs 32 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a585b4a9649364a273a843804350a27261903184b998a763a7a697a09770a4a674937491749764a2738273a24321437043a840324074308473a043704390414031))).map Grid.toRows)
private def box11138_0_gram8_run0 : Option (Grid 12) := box11138_0_gram8_run0Rows.map Grid.ofRows
private theorem box11138_0_gram8_run0_eq : (box11138_0_gram4_right.bind (run row11138Orientation.signs 32 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a585b4a9649364a273a843804350a27261903184b998a763a7a697a09770a4a674937491749764a2738273a24321437043a840324074308473a043704390414031)) = box11138_0_gram8_run0 := by decide +kernel

private def box11138_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram8_run0.bind (run row11138Orientation.signs 15 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a5))).map Grid.toRows)
private def box11138_0_gram8_run32 : Option (Grid 12) := box11138_0_gram8_run32Rows.map Grid.ofRows
private theorem box11138_0_gram8_run32_eq : (box11138_0_gram8_run0.bind (run row11138Orientation.signs 15 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a5)) = box11138_0_gram8_run32 := by decide +kernel

private theorem box11138_0_gram8_run : box11138_0_gram4_right.bind (run row11138Orientation.signs 47 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a585b4a9649364a273a843804350a27261903184b998a763a7a697a09770a4a674937491749764a2738273a24321437043a840324074308473a043704390414031) = box11138_0_gram8_run32 :=
  run_from_eq row11138Orientation.signs 32 15 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a585b4a9649364a273a843804350a27261903184b998a763a7a697a09770a4a674937491749764a2738273a24321437043a840324074308473a043704390414031 box11138_0_gram8_run0_eq (box11138_0_gram8_run32_eq)

def box11138_0_gram8 : Tree 12 := .close 47 0x54a3548353a2854254a085408240532084b953b8b39898a7a097a38782a585b4a9649364a273a843804350a27261903184b998a763a7a697a09770a4a674937491749764a2738273a24321437043a840324074308473a043704390414031
private theorem box11138_0_gram8_checked : box11138_0_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram8_run (by decide +kernel)

def box11138_0_gram4 : Tree 12 := .split 0 0x0 3 4 (34864751577266) box11138_0_gram5 box11138_0_gram8
private theorem box11138_0_gram4_checked : box11138_0_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram4_run box11138_0_gram4_left_eq box11138_0_gram4_right_eq box11138_0_gram5_checked box11138_0_gram8_checked

private def box11138_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram3_right.bind (run row11138Orientation.signs 3 0x63a7a6749764))).map Grid.toRows)
private def box11138_0_gram9_run0 : Option (Grid 12) := box11138_0_gram9_run0Rows.map Grid.ofRows
private theorem box11138_0_gram9_run0_eq : (box11138_0_gram3_right.bind (run row11138Orientation.signs 3 0x63a7a6749764)) = box11138_0_gram9_run0 := by decide +kernel

private theorem box11138_0_gram9_run : box11138_0_gram3_right.bind (run row11138Orientation.signs 3 0x63a7a6749764) = box11138_0_gram9_run0 :=
  box11138_0_gram9_run0_eq

private def box11138_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram9_run0 0 0 3 4 (34864751577266) false).map Grid.toRows)
private def box11138_0_gram9_left : Option (Grid 12) := box11138_0_gram9_leftRows.map Grid.ofRows
private theorem box11138_0_gram9_left_eq : splitChild? row11138Orientation.signs box11138_0_gram9_run0 0 0 3 4 (34864751577266) false = box11138_0_gram9_left := by decide +kernel

private def box11138_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram9_run0 0 0 3 4 (34864751577266) true).map Grid.toRows)
private def box11138_0_gram9_right : Option (Grid 12) := box11138_0_gram9_rightRows.map Grid.ofRows
private theorem box11138_0_gram9_right_eq : splitChild? row11138Orientation.signs box11138_0_gram9_run0 0 0 3 4 (34864751577266) true = box11138_0_gram9_right := by decide +kernel

private def box11138_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram9_left.bind (run row11138Orientation.signs 13 0x84a7a872824384a7a872824384a7a872827372a3a24332404031))).map Grid.toRows)
private def box11138_0_gram10_run0 : Option (Grid 12) := box11138_0_gram10_run0Rows.map Grid.ofRows
private theorem box11138_0_gram10_run0_eq : (box11138_0_gram9_left.bind (run row11138Orientation.signs 13 0x84a7a872824384a7a872824384a7a872827372a3a24332404031)) = box11138_0_gram10_run0 := by decide +kernel

private theorem box11138_0_gram10_run : box11138_0_gram9_left.bind (run row11138Orientation.signs 13 0x84a7a872824384a7a872824384a7a872827372a3a24332404031) = box11138_0_gram10_run0 :=
  box11138_0_gram10_run0_eq

private def box11138_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram10_run0 0 0 4 7 (-142885472278973) false).map Grid.toRows)
private def box11138_0_gram10_left : Option (Grid 12) := box11138_0_gram10_leftRows.map Grid.ofRows
private theorem box11138_0_gram10_left_eq : splitChild? row11138Orientation.signs box11138_0_gram10_run0 0 0 4 7 (-142885472278973) false = box11138_0_gram10_left := by decide +kernel

private def box11138_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram10_run0 0 0 4 7 (-142885472278973) true).map Grid.toRows)
private def box11138_0_gram10_right : Option (Grid 12) := box11138_0_gram10_rightRows.map Grid.ofRows
private theorem box11138_0_gram10_right_eq : splitChild? row11138Orientation.signs box11138_0_gram10_run0 0 0 4 7 (-142885472278973) true = box11138_0_gram10_right := by decide +kernel

private def box11138_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram10_left.bind (run row11138Orientation.signs 11 0x847384a7a964a843a87284a763a4a674976484738243))).map Grid.toRows)
private def box11138_0_gram11_run0 : Option (Grid 12) := box11138_0_gram11_run0Rows.map Grid.ofRows
private theorem box11138_0_gram11_run0_eq : (box11138_0_gram10_left.bind (run row11138Orientation.signs 11 0x847384a7a964a843a87284a763a4a674976484738243)) = box11138_0_gram11_run0 := by decide +kernel

private theorem box11138_0_gram11_run : box11138_0_gram10_left.bind (run row11138Orientation.signs 11 0x847384a7a964a843a87284a763a4a674976484738243) = box11138_0_gram11_run0 :=
  box11138_0_gram11_run0_eq

private def box11138_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram11_run0 0 0 3 4 (24237314825588) false).map Grid.toRows)
private def box11138_0_gram11_left : Option (Grid 12) := box11138_0_gram11_leftRows.map Grid.ofRows
private theorem box11138_0_gram11_left_eq : splitChild? row11138Orientation.signs box11138_0_gram11_run0 0 0 3 4 (24237314825588) false = box11138_0_gram11_left := by decide +kernel

private def box11138_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram11_run0 0 0 3 4 (24237314825588) true).map Grid.toRows)
private def box11138_0_gram11_right : Option (Grid 12) := box11138_0_gram11_rightRows.map Grid.ofRows
private theorem box11138_0_gram11_right_eq : splitChild? row11138Orientation.signs box11138_0_gram11_run0 0 0 3 4 (24237314825588) true = box11138_0_gram11_right := by decide +kernel

private def box11138_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram11_left.bind (run row11138Orientation.signs 18 0xb394b384b493b482937272612130b39898a7937493648243324032846374826484734031))).map Grid.toRows)
private def box11138_0_gram12_run0 : Option (Grid 12) := box11138_0_gram12_run0Rows.map Grid.ofRows
private theorem box11138_0_gram12_run0_eq : (box11138_0_gram11_left.bind (run row11138Orientation.signs 18 0xb394b384b493b482937272612130b39898a7937493648243324032846374826484734031)) = box11138_0_gram12_run0 := by decide +kernel

private theorem box11138_0_gram12_run : box11138_0_gram11_left.bind (run row11138Orientation.signs 18 0xb394b384b493b482937272612130b39898a7937493648243324032846374826484734031) = box11138_0_gram12_run0 :=
  box11138_0_gram12_run0_eq

def box11138_0_gram12 : Tree 12 := .close 18 0xb394b384b493b482937272612130b39898a7937493648243324032846374826484734031
private theorem box11138_0_gram12_checked : box11138_0_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box11138_0_gram12_run (by decide +kernel)

private def box11138_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram11_right.bind (run row11138Orientation.signs 17 0x93b898a7b3949364b482a87263428240324084b998a7937482648473a84380434031))).map Grid.toRows)
private def box11138_0_gram13_run0 : Option (Grid 12) := box11138_0_gram13_run0Rows.map Grid.ofRows
private theorem box11138_0_gram13_run0_eq : (box11138_0_gram11_right.bind (run row11138Orientation.signs 17 0x93b898a7b3949364b482a87263428240324084b998a7937482648473a84380434031)) = box11138_0_gram13_run0 := by decide +kernel

private theorem box11138_0_gram13_run : box11138_0_gram11_right.bind (run row11138Orientation.signs 17 0x93b898a7b3949364b482a87263428240324084b998a7937482648473a84380434031) = box11138_0_gram13_run0 :=
  box11138_0_gram13_run0_eq

def box11138_0_gram13 : Tree 12 := .close 17 0x93b898a7b3949364b482a87263428240324084b998a7937482648473a84380434031
private theorem box11138_0_gram13_checked : box11138_0_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram13_run (by decide +kernel)

def box11138_0_gram11 : Tree 12 := .split 11 0x847384a7a964a843a87284a763a4a674976484738243 3 4 (24237314825588) box11138_0_gram12 box11138_0_gram13
private theorem box11138_0_gram11_checked : box11138_0_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram11_run box11138_0_gram11_left_eq box11138_0_gram11_right_eq box11138_0_gram12_checked box11138_0_gram13_checked

private def box11138_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram10_right.bind (run row11138Orientation.signs 7 0x4276724372612130328482648473))).map Grid.toRows)
private def box11138_0_gram14_run0 : Option (Grid 12) := box11138_0_gram14_run0Rows.map Grid.ofRows
private theorem box11138_0_gram14_run0_eq : (box11138_0_gram10_right.bind (run row11138Orientation.signs 7 0x4276724372612130328482648473)) = box11138_0_gram14_run0 := by decide +kernel

private theorem box11138_0_gram14_run : box11138_0_gram10_right.bind (run row11138Orientation.signs 7 0x4276724372612130328482648473) = box11138_0_gram14_run0 :=
  box11138_0_gram14_run0_eq

def box11138_0_gram14 : Tree 12 := .close 7 0x4276724372612130328482648473
private theorem box11138_0_gram14_checked : box11138_0_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram14_run (by decide +kernel)

def box11138_0_gram10 : Tree 12 := .split 13 0x84a7a872824384a7a872824384a7a872827372a3a24332404031 4 7 (-142885472278973) box11138_0_gram11 box11138_0_gram14
private theorem box11138_0_gram10_checked : box11138_0_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram10_run box11138_0_gram10_left_eq box11138_0_gram10_right_eq box11138_0_gram11_checked box11138_0_gram14_checked

private def box11138_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram9_right.bind (run row11138Orientation.signs 32 0x54a3548353428432548042808540842084b998a782a55084804353a250a2a872846254a085405340532084b998a7a273824354a250a2a8727261824084b998a7a964a2738273a863a643a2432143634232408473a0434031))).map Grid.toRows)
private def box11138_0_gram15_run0 : Option (Grid 12) := box11138_0_gram15_run0Rows.map Grid.ofRows
private theorem box11138_0_gram15_run0_eq : (box11138_0_gram9_right.bind (run row11138Orientation.signs 32 0x54a3548353428432548042808540842084b998a782a55084804353a250a2a872846254a085405340532084b998a7a273824354a250a2a8727261824084b998a7a964a2738273a863a643a2432143634232408473a0434031)) = box11138_0_gram15_run0 := by decide +kernel

private def box11138_0_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram15_run0.bind (run row11138Orientation.signs 12 0x54a3548353428432548042808540842084b998a782a55084))).map Grid.toRows)
private def box11138_0_gram15_run32 : Option (Grid 12) := box11138_0_gram15_run32Rows.map Grid.ofRows
private theorem box11138_0_gram15_run32_eq : (box11138_0_gram15_run0.bind (run row11138Orientation.signs 12 0x54a3548353428432548042808540842084b998a782a55084)) = box11138_0_gram15_run32 := by decide +kernel

private theorem box11138_0_gram15_run : box11138_0_gram9_right.bind (run row11138Orientation.signs 44 0x54a3548353428432548042808540842084b998a782a55084804353a250a2a872846254a085405340532084b998a7a273824354a250a2a8727261824084b998a7a964a2738273a863a643a2432143634232408473a0434031) = box11138_0_gram15_run32 :=
  run_from_eq row11138Orientation.signs 32 12 0x54a3548353428432548042808540842084b998a782a55084804353a250a2a872846254a085405340532084b998a7a273824354a250a2a8727261824084b998a7a964a2738273a863a643a2432143634232408473a0434031 box11138_0_gram15_run0_eq (box11138_0_gram15_run32_eq)

def box11138_0_gram15 : Tree 12 := .close 44 0x54a3548353428432548042808540842084b998a782a55084804353a250a2a872846254a085405340532084b998a7a273824354a250a2a8727261824084b998a7a964a2738273a863a643a2432143634232408473a0434031
private theorem box11138_0_gram15_checked : box11138_0_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram15_run (by decide +kernel)

def box11138_0_gram9 : Tree 12 := .split 3 0x63a7a6749764 3 4 (34864751577266) box11138_0_gram10 box11138_0_gram15
private theorem box11138_0_gram9_checked : box11138_0_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_0_gram9_run box11138_0_gram9_left_eq box11138_0_gram9_right_eq box11138_0_gram10_checked box11138_0_gram15_checked

def box11138_0_gram3 : Tree 12 := .split 4 0xa042a24332404031 4 7 (-163309421201131) box11138_0_gram4 box11138_0_gram9
private theorem box11138_0_gram3_checked : box11138_0_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram3_run box11138_0_gram3_left_eq box11138_0_gram3_right_eq box11138_0_gram4_checked box11138_0_gram9_checked

private def box11138_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram2_right.bind (run row11138Orientation.signs 12 0x84a78273a8637261a697a674214363423240743070414031))).map Grid.toRows)
private def box11138_0_gram16_run0 : Option (Grid 12) := box11138_0_gram16_run0Rows.map Grid.ofRows
private theorem box11138_0_gram16_run0_eq : (box11138_0_gram2_right.bind (run row11138Orientation.signs 12 0x84a78273a8637261a697a674214363423240743070414031)) = box11138_0_gram16_run0 := by decide +kernel

private theorem box11138_0_gram16_run : box11138_0_gram2_right.bind (run row11138Orientation.signs 12 0x84a78273a8637261a697a674214363423240743070414031) = box11138_0_gram16_run0 :=
  box11138_0_gram16_run0_eq

private def box11138_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram16_run0 0 0 4 7 (-149429503867632) false).map Grid.toRows)
private def box11138_0_gram16_left : Option (Grid 12) := box11138_0_gram16_leftRows.map Grid.ofRows
private theorem box11138_0_gram16_left_eq : splitChild? row11138Orientation.signs box11138_0_gram16_run0 0 0 4 7 (-149429503867632) false = box11138_0_gram16_left := by decide +kernel

private def box11138_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram16_run0 0 0 4 7 (-149429503867632) true).map Grid.toRows)
private def box11138_0_gram16_right : Option (Grid 12) := box11138_0_gram16_rightRows.map Grid.ofRows
private theorem box11138_0_gram16_right_eq : splitChild? row11138Orientation.signs box11138_0_gram16_run0 0 0 4 7 (-149429503867632) true = box11138_0_gram16_right := by decide +kernel

private def box11138_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram16_left.bind (run row11138Orientation.signs 32 0x82a5a273a243a840854082403240542084b998a7a09743769074a96497649043704393625062904140313240743063a7a69743876084a6749374976484737043))).map Grid.toRows)
private def box11138_0_gram17_run0 : Option (Grid 12) := box11138_0_gram17_run0Rows.map Grid.ofRows
private theorem box11138_0_gram17_run0_eq : (box11138_0_gram16_left.bind (run row11138Orientation.signs 32 0x82a5a273a243a840854082403240542084b998a7a09743769074a96497649043704393625062904140313240743063a7a69743876084a6749374976484737043)) = box11138_0_gram17_run0 := by decide +kernel

private theorem box11138_0_gram17_run : box11138_0_gram16_left.bind (run row11138Orientation.signs 32 0x82a5a273a243a840854082403240542084b998a7a09743769074a96497649043704393625062904140313240743063a7a69743876084a6749374976484737043) = box11138_0_gram17_run0 :=
  box11138_0_gram17_run0_eq

def box11138_0_gram17 : Tree 12 := .close 32 0x82a5a273a243a840854082403240542084b998a7a09743769074a96497649043704393625062904140313240743063a7a69743876084a6749374976484737043
private theorem box11138_0_gram17_checked : box11138_0_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box11138_0_gram17_run (by decide +kernel)

private def box11138_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram16_right.bind (run row11138Orientation.signs 18 0x84b9b4828462824084b998a7a964a8638462824084b998a763a7a974a674976484628240))).map Grid.toRows)
private def box11138_0_gram18_run0 : Option (Grid 12) := box11138_0_gram18_run0Rows.map Grid.ofRows
private theorem box11138_0_gram18_run0_eq : (box11138_0_gram16_right.bind (run row11138Orientation.signs 18 0x84b9b4828462824084b998a7a964a8638462824084b998a763a7a974a674976484628240)) = box11138_0_gram18_run0 := by decide +kernel

private theorem box11138_0_gram18_run : box11138_0_gram16_right.bind (run row11138Orientation.signs 18 0x84b9b4828462824084b998a7a964a8638462824084b998a763a7a974a674976484628240) = box11138_0_gram18_run0 :=
  box11138_0_gram18_run0_eq

def box11138_0_gram18 : Tree 12 := .close 18 0x84b9b4828462824084b998a7a964a8638462824084b998a763a7a974a674976484628240
private theorem box11138_0_gram18_checked : box11138_0_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram18_run (by decide +kernel)

def box11138_0_gram16 : Tree 12 := .split 12 0x84a78273a8637261a697a674214363423240743070414031 4 7 (-149429503867632) box11138_0_gram17 box11138_0_gram18
private theorem box11138_0_gram16_checked : box11138_0_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_0_gram16_run box11138_0_gram16_left_eq box11138_0_gram16_right_eq box11138_0_gram17_checked box11138_0_gram18_checked

def box11138_0_gram2 : Tree 12 := .split 0 0x0 3 4 (56119625080622) box11138_0_gram3 box11138_0_gram16
private theorem box11138_0_gram2_checked : box11138_0_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram2_run box11138_0_gram2_left_eq box11138_0_gram2_right_eq box11138_0_gram3_checked box11138_0_gram16_checked

private theorem box11138_0_gram19_run : box11138_0_gram1_right.bind (run row11138Orientation.signs 0 0x0) = box11138_0_gram1_right :=
  run_from_zero row11138Orientation.signs 0 box11138_0_gram1_right

private def box11138_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram1_right 0 0 3 4 (56119625080622) false).map Grid.toRows)
private def box11138_0_gram19_left : Option (Grid 12) := box11138_0_gram19_leftRows.map Grid.ofRows
private theorem box11138_0_gram19_left_eq : splitChild? row11138Orientation.signs box11138_0_gram1_right 0 0 3 4 (56119625080622) false = box11138_0_gram19_left := by decide +kernel

private def box11138_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram1_right 0 0 3 4 (56119625080622) true).map Grid.toRows)
private def box11138_0_gram19_right : Option (Grid 12) := box11138_0_gram19_rightRows.map Grid.ofRows
private theorem box11138_0_gram19_right_eq : splitChild? row11138Orientation.signs box11138_0_gram1_right 0 0 3 4 (56119625080622) true = box11138_0_gram19_right := by decide +kernel

private def box11138_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram19_left.bind (run row11138Orientation.signs 5 0x213072a4a24332404031))).map Grid.toRows)
private def box11138_0_gram20_run0 : Option (Grid 12) := box11138_0_gram20_run0Rows.map Grid.ofRows
private theorem box11138_0_gram20_run0_eq : (box11138_0_gram19_left.bind (run row11138Orientation.signs 5 0x213072a4a24332404031)) = box11138_0_gram20_run0 := by decide +kernel

private theorem box11138_0_gram20_run : box11138_0_gram19_left.bind (run row11138Orientation.signs 5 0x213072a4a24332404031) = box11138_0_gram20_run0 :=
  box11138_0_gram20_run0_eq

private def box11138_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram20_run0 0 0 4 7 (-81613625512500) false).map Grid.toRows)
private def box11138_0_gram20_left : Option (Grid 12) := box11138_0_gram20_leftRows.map Grid.ofRows
private theorem box11138_0_gram20_left_eq : splitChild? row11138Orientation.signs box11138_0_gram20_run0 0 0 4 7 (-81613625512500) false = box11138_0_gram20_left := by decide +kernel

private def box11138_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram20_run0 0 0 4 7 (-81613625512500) true).map Grid.toRows)
private def box11138_0_gram20_right : Option (Grid 12) := box11138_0_gram20_rightRows.map Grid.ofRows
private theorem box11138_0_gram20_right_eq : splitChild? row11138Orientation.signs box11138_0_gram20_run0 0 0 4 7 (-81613625512500) true = box11138_0_gram20_right := by decide +kernel

private def box11138_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram20_left.bind (run row11138Orientation.signs 10 0x327672433210219663a4a6749274917497647264))).map Grid.toRows)
private def box11138_0_gram21_run0 : Option (Grid 12) := box11138_0_gram21_run0Rows.map Grid.ofRows
private theorem box11138_0_gram21_run0_eq : (box11138_0_gram20_left.bind (run row11138Orientation.signs 10 0x327672433210219663a4a6749274917497647264)) = box11138_0_gram21_run0 := by decide +kernel

private theorem box11138_0_gram21_run : box11138_0_gram20_left.bind (run row11138Orientation.signs 10 0x327672433210219663a4a6749274917497647264) = box11138_0_gram21_run0 :=
  box11138_0_gram21_run0_eq

def box11138_0_gram21 : Tree 12 := .close 10 0x327672433210219663a4a6749274917497647264
private theorem box11138_0_gram21_checked : box11138_0_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box11138_0_gram21_run (by decide +kernel)

private def box11138_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram20_right.bind (run row11138Orientation.signs 4 0x42a3a27342737243))).map Grid.toRows)
private def box11138_0_gram22_run0 : Option (Grid 12) := box11138_0_gram22_run0Rows.map Grid.ofRows
private theorem box11138_0_gram22_run0_eq : (box11138_0_gram20_right.bind (run row11138Orientation.signs 4 0x42a3a27342737243)) = box11138_0_gram22_run0 := by decide +kernel

private theorem box11138_0_gram22_run : box11138_0_gram20_right.bind (run row11138Orientation.signs 4 0x42a3a27342737243) = box11138_0_gram22_run0 :=
  box11138_0_gram22_run0_eq

def box11138_0_gram22 : Tree 12 := .close 4 0x42a3a27342737243
private theorem box11138_0_gram22_checked : box11138_0_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram22_run (by decide +kernel)

def box11138_0_gram20 : Tree 12 := .split 5 0x213072a4a24332404031 4 7 (-81613625512500) box11138_0_gram21 box11138_0_gram22
private theorem box11138_0_gram20_checked : box11138_0_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram19_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram20_run box11138_0_gram20_left_eq box11138_0_gram20_right_eq box11138_0_gram21_checked box11138_0_gram22_checked

private def box11138_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram19_right.bind (run row11138Orientation.signs 32 0x84a7a872824084a7a8728462824084a7a8728462a132824084a77264b254a2738273a87291728462743221304276726472a38273a243743232404276927472a3a24332404031))).map Grid.toRows)
private def box11138_0_gram23_run0 : Option (Grid 12) := box11138_0_gram23_run0Rows.map Grid.ofRows
private theorem box11138_0_gram23_run0_eq : (box11138_0_gram19_right.bind (run row11138Orientation.signs 32 0x84a7a872824084a7a8728462824084a7a8728462a132824084a77264b254a2738273a87291728462743221304276726472a38273a243743232404276927472a3a24332404031)) = box11138_0_gram23_run0 := by decide +kernel

private def box11138_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram23_run0.bind (run row11138Orientation.signs 3 0x84a7a8728240))).map Grid.toRows)
private def box11138_0_gram23_run32 : Option (Grid 12) := box11138_0_gram23_run32Rows.map Grid.ofRows
private theorem box11138_0_gram23_run32_eq : (box11138_0_gram23_run0.bind (run row11138Orientation.signs 3 0x84a7a8728240)) = box11138_0_gram23_run32 := by decide +kernel

private theorem box11138_0_gram23_run : box11138_0_gram19_right.bind (run row11138Orientation.signs 35 0x84a7a872824084a7a8728462824084a7a8728462a132824084a77264b254a2738273a87291728462743221304276726472a38273a243743232404276927472a3a24332404031) = box11138_0_gram23_run32 :=
  run_from_eq row11138Orientation.signs 32 3 0x84a7a872824084a7a8728462824084a7a8728462a132824084a77264b254a2738273a87291728462743221304276726472a38273a243743232404276927472a3a24332404031 box11138_0_gram23_run0_eq (box11138_0_gram23_run32_eq)

private def box11138_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram23_run32 0 0 4 7 (-92592677602708) false).map Grid.toRows)
private def box11138_0_gram23_left : Option (Grid 12) := box11138_0_gram23_leftRows.map Grid.ofRows
private theorem box11138_0_gram23_left_eq : splitChild? row11138Orientation.signs box11138_0_gram23_run32 0 0 4 7 (-92592677602708) false = box11138_0_gram23_left := by decide +kernel

private def box11138_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_0_gram23_run32 0 0 4 7 (-92592677602708) true).map Grid.toRows)
private def box11138_0_gram23_right : Option (Grid 12) := box11138_0_gram23_rightRows.map Grid.ofRows
private theorem box11138_0_gram23_right_eq : splitChild? row11138Orientation.signs box11138_0_gram23_run32 0 0 4 7 (-92592677602708) true = box11138_0_gram23_right := by decide +kernel

private def box11138_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram23_left.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a864b48284629340824084b998a786a793a74296a96482738073a87293728462906270429261726193419041824084a7219661a46084a674a174917497647264a87284628240))).map Grid.toRows)
private def box11138_0_gram24_run0 : Option (Grid 12) := box11138_0_gram24_run0Rows.map Grid.ofRows
private theorem box11138_0_gram24_run0_eq : (box11138_0_gram23_left.bind (run row11138Orientation.signs 32 0x43b993b8b39898a7b394a864b48284629340824084b998a786a793a74296a96482738073a87293728462906270429261726193419041824084a7219661a46084a674a174917497647264a87284628240)) = box11138_0_gram24_run0 := by decide +kernel

private def box11138_0_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram24_run0.bind (run row11138Orientation.signs 8 0x43b993b8b39898a7b394a864b4828462))).map Grid.toRows)
private def box11138_0_gram24_run32 : Option (Grid 12) := box11138_0_gram24_run32Rows.map Grid.ofRows
private theorem box11138_0_gram24_run32_eq : (box11138_0_gram24_run0.bind (run row11138Orientation.signs 8 0x43b993b8b39898a7b394a864b4828462)) = box11138_0_gram24_run32 := by decide +kernel

private theorem box11138_0_gram24_run : box11138_0_gram23_left.bind (run row11138Orientation.signs 40 0x43b993b8b39898a7b394a864b48284629340824084b998a786a793a74296a96482738073a87293728462906270429261726193419041824084a7219661a46084a674a174917497647264a87284628240) = box11138_0_gram24_run32 :=
  run_from_eq row11138Orientation.signs 32 8 0x43b993b8b39898a7b394a864b48284629340824084b998a786a793a74296a96482738073a87293728462906270429261726193419041824084a7219661a46084a674a174917497647264a87284628240 box11138_0_gram24_run0_eq (box11138_0_gram24_run32_eq)

def box11138_0_gram24 : Tree 12 := .close 40 0x43b993b8b39898a7b394a864b48284629340824084b998a786a793a74296a96482738073a87293728462906270429261726193419041824084a7219661a46084a674a174917497647264a87284628240
private theorem box11138_0_gram24_checked : box11138_0_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box11138_0_gram24_run (by decide +kernel)

private def box11138_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram23_right.bind (run row11138Orientation.signs 3 0x743242717241))).map Grid.toRows)
private def box11138_0_gram25_run0 : Option (Grid 12) := box11138_0_gram25_run0Rows.map Grid.ofRows
private theorem box11138_0_gram25_run0_eq : (box11138_0_gram23_right.bind (run row11138Orientation.signs 3 0x743242717241)) = box11138_0_gram25_run0 := by decide +kernel

private theorem box11138_0_gram25_run : box11138_0_gram23_right.bind (run row11138Orientation.signs 3 0x743242717241) = box11138_0_gram25_run0 :=
  box11138_0_gram25_run0_eq

def box11138_0_gram25 : Tree 12 := .close 3 0x743242717241
private theorem box11138_0_gram25_checked : box11138_0_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram25_run (by decide +kernel)

def box11138_0_gram23 : Tree 12 := .split 35 0x84a7a872824084a7a8728462824084a7a8728462a132824084a77264b254a2738273a87291728462743221304276726472a38273a243743232404276927472a3a24332404031 4 7 (-92592677602708) box11138_0_gram24 box11138_0_gram25
private theorem box11138_0_gram23_checked : box11138_0_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram19_right = true :=
  Tree.checkToFrom_split_eq box11138_0_gram23_run box11138_0_gram23_left_eq box11138_0_gram23_right_eq box11138_0_gram24_checked box11138_0_gram25_checked

def box11138_0_gram19 : Tree 12 := .split 0 0x0 3 4 (56119625080622) box11138_0_gram20 box11138_0_gram23
private theorem box11138_0_gram19_checked : box11138_0_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_0_gram19_run box11138_0_gram19_left_eq box11138_0_gram19_right_eq box11138_0_gram20_checked box11138_0_gram23_checked

def box11138_0_gram1 : Tree 12 := .split 1 0x3210 4 7 (-122461523356815) box11138_0_gram2 box11138_0_gram19
private theorem box11138_0_gram1_checked : box11138_0_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_0_gram1_run box11138_0_gram1_left_eq box11138_0_gram1_right_eq box11138_0_gram2_checked box11138_0_gram19_checked

private def box11138_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_0_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_0_gram26_run0 : Option (Grid 12) := box11138_0_gram26_run0Rows.map Grid.ofRows
private theorem box11138_0_gram26_run0_eq : (box11138_0_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_0_gram26_run0 := by decide +kernel

private theorem box11138_0_gram26_run : box11138_0_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_0_gram26_run0 :=
  box11138_0_gram26_run0_eq

def box11138_0_gram26 : Tree 12 := .close 1 0x3041
private theorem box11138_0_gram26_checked : box11138_0_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_0_gram26_run (by decide +kernel)

def box11138_0_gram0 : Tree 12 := .split 0 0x0 3 4 (98629372087334) box11138_0_gram1 box11138_0_gram26
private theorem box11138_0_gram0_checked : box11138_0_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_0_start = true :=
  Tree.checkToFrom_split_eq box11138_0_gram0_run box11138_0_gram0_left_eq box11138_0_gram0_right_eq box11138_0_gram1_checked box11138_0_gram26_checked

def box11138_0 : CoherenceTree 12 := .box box11138_0_gram0

theorem box11138_0_checked : box11138_0.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box11138_0_gram0)
    box11138_0_start_eq box11138_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
