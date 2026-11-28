module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11133_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11133Pattern row11133Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box11133_9_start : Option (Grid 12) := box11133_9_startRows.map Grid.ofRows
private theorem box11133_9_start_eq : (some (angleStart row11133Pattern row11133Cuts (207112806300908, 207482242207841))) = box11133_9_start := by decide +kernel

private def box11133_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b595a75142b042))).map Grid.toRows)
private def box11133_9_gram0_run0 : Option (Grid 12) := box11133_9_gram0_run0Rows.map Grid.ofRows
private theorem box11133_9_gram0_run0_eq : (box11133_9_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b595a75142b042)) = box11133_9_gram0_run0 := by decide +kernel

private theorem box11133_9_gram0_run : box11133_9_start.bind (run row11133Orientation.signs 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b595a75142b042) = box11133_9_gram0_run0 :=
  box11133_9_gram0_run0_eq

private def box11133_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram0_run0 0 0 3 6 (113567028078271) false).map Grid.toRows)
private def box11133_9_gram0_left : Option (Grid 12) := box11133_9_gram0_leftRows.map Grid.ofRows
private theorem box11133_9_gram0_left_eq : splitChild? row11133Orientation.signs box11133_9_gram0_run0 0 0 3 6 (113567028078271) false = box11133_9_gram0_left := by decide +kernel

private def box11133_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram0_run0 0 0 3 6 (113567028078271) true).map Grid.toRows)
private def box11133_9_gram0_right : Option (Grid 12) := box11133_9_gram0_rightRows.map Grid.ofRows
private theorem box11133_9_gram0_right_eq : splitChild? row11133Orientation.signs box11133_9_gram0_run0 0 0 3 6 (113567028078271) true = box11133_9_gram0_right := by decide +kernel

private theorem box11133_9_gram1_run : box11133_9_gram0_left.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram0_left :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram0_left

private def box11133_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram0_left 0 0 3 4 (103172542534525) false).map Grid.toRows)
private def box11133_9_gram1_left : Option (Grid 12) := box11133_9_gram1_leftRows.map Grid.ofRows
private theorem box11133_9_gram1_left_eq : splitChild? row11133Orientation.signs box11133_9_gram0_left 0 0 3 4 (103172542534525) false = box11133_9_gram1_left := by decide +kernel

private def box11133_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram0_left 0 0 3 4 (103172542534525) true).map Grid.toRows)
private def box11133_9_gram1_right : Option (Grid 12) := box11133_9_gram1_rightRows.map Grid.ofRows
private theorem box11133_9_gram1_right_eq : splitChild? row11133Orientation.signs box11133_9_gram0_left 0 0 3 4 (103172542534525) true = box11133_9_gram1_right := by decide +kernel

private def box11133_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram1_left.bind (run row11133Orientation.signs 2 0x32102140))).map Grid.toRows)
private def box11133_9_gram2_run0 : Option (Grid 12) := box11133_9_gram2_run0Rows.map Grid.ofRows
private theorem box11133_9_gram2_run0_eq : (box11133_9_gram1_left.bind (run row11133Orientation.signs 2 0x32102140)) = box11133_9_gram2_run0 := by decide +kernel

private theorem box11133_9_gram2_run : box11133_9_gram1_left.bind (run row11133Orientation.signs 2 0x32102140) = box11133_9_gram2_run0 :=
  box11133_9_gram2_run0_eq

private def box11133_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram2_run0 0 0 3 6 (68442217470092) false).map Grid.toRows)
private def box11133_9_gram2_left : Option (Grid 12) := box11133_9_gram2_leftRows.map Grid.ofRows
private theorem box11133_9_gram2_left_eq : splitChild? row11133Orientation.signs box11133_9_gram2_run0 0 0 3 6 (68442217470092) false = box11133_9_gram2_left := by decide +kernel

private def box11133_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram2_run0 0 0 3 6 (68442217470092) true).map Grid.toRows)
private def box11133_9_gram2_right : Option (Grid 12) := box11133_9_gram2_rightRows.map Grid.ofRows
private theorem box11133_9_gram2_right_eq : splitChild? row11133Orientation.signs box11133_9_gram2_run0 0 0 3 6 (68442217470092) true = box11133_9_gram2_right := by decide +kernel

private theorem box11133_9_gram3_run : box11133_9_gram2_left.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram2_left :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram2_left

private def box11133_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram2_left 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11133_9_gram3_left : Option (Grid 12) := box11133_9_gram3_leftRows.map Grid.ofRows
private theorem box11133_9_gram3_left_eq : splitChild? row11133Orientation.signs box11133_9_gram2_left 0 0 3 4 (63244974698219) false = box11133_9_gram3_left := by decide +kernel

private def box11133_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram2_left 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11133_9_gram3_right : Option (Grid 12) := box11133_9_gram3_rightRows.map Grid.ofRows
private theorem box11133_9_gram3_right_eq : splitChild? row11133Orientation.signs box11133_9_gram2_left 0 0 3 4 (63244974698219) true = box11133_9_gram3_right := by decide +kernel

private def box11133_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram3_left.bind (run row11133Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11133_9_gram4_run0 : Option (Grid 12) := box11133_9_gram4_run0Rows.map Grid.ofRows
private theorem box11133_9_gram4_run0_eq : (box11133_9_gram3_left.bind (run row11133Orientation.signs 2 0x32404031)) = box11133_9_gram4_run0 := by decide +kernel

private theorem box11133_9_gram4_run : box11133_9_gram3_left.bind (run row11133Orientation.signs 2 0x32404031) = box11133_9_gram4_run0 :=
  box11133_9_gram4_run0_eq

private def box11133_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram4_run0 0 0 3 6 (45879812166003) false).map Grid.toRows)
private def box11133_9_gram4_left : Option (Grid 12) := box11133_9_gram4_leftRows.map Grid.ofRows
private theorem box11133_9_gram4_left_eq : splitChild? row11133Orientation.signs box11133_9_gram4_run0 0 0 3 6 (45879812166003) false = box11133_9_gram4_left := by decide +kernel

private def box11133_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram4_run0 0 0 3 6 (45879812166003) true).map Grid.toRows)
private def box11133_9_gram4_right : Option (Grid 12) := box11133_9_gram4_rightRows.map Grid.ofRows
private theorem box11133_9_gram4_right_eq : splitChild? row11133Orientation.signs box11133_9_gram4_run0 0 0 3 6 (45879812166003) true = box11133_9_gram4_right := by decide +kernel

private def box11133_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram4_left.bind (run row11133Orientation.signs 32 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b24321303210a2b5b2a542632163b24321303210a2b5b2a542632163b2433210a2b5b2a542632163b2433260a2b54263b243603232602140b3989364406360326031))).map Grid.toRows)
private def box11133_9_gram5_run0 : Option (Grid 12) := box11133_9_gram5_run0Rows.map Grid.ofRows
private theorem box11133_9_gram5_run0_eq : (box11133_9_gram4_left.bind (run row11133Orientation.signs 32 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b24321303210a2b5b2a542632163b24321303210a2b5b2a542632163b2433210a2b5b2a542632163b2433260a2b54263b243603232602140b3989364406360326031)) = box11133_9_gram5_run0 := by decide +kernel

private def box11133_9_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram5_run0.bind (run row11133Orientation.signs 32 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b243))).map Grid.toRows)
private def box11133_9_gram5_run32 : Option (Grid 12) := box11133_9_gram5_run32Rows.map Grid.ofRows
private theorem box11133_9_gram5_run32_eq : (box11133_9_gram5_run0.bind (run row11133Orientation.signs 32 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b243)) = box11133_9_gram5_run32 := by decide +kernel

private def box11133_9_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram5_run32.bind (run row11133Orientation.signs 7 0xb29692b4b694b9834263b643b652))).map Grid.toRows)
private def box11133_9_gram5_run64 : Option (Grid 12) := box11133_9_gram5_run64Rows.map Grid.ofRows
private theorem box11133_9_gram5_run64_eq : (box11133_9_gram5_run32.bind (run row11133Orientation.signs 7 0xb29692b4b694b9834263b643b652)) = box11133_9_gram5_run64 := by decide +kernel

private theorem box11133_9_gram5_run : box11133_9_gram4_left.bind (run row11133Orientation.signs 71 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b24321303210a2b5b2a542632163b24321303210a2b5b2a542632163b2433210a2b5b2a542632163b2433260a2b54263b243603232602140b3989364406360326031) = box11133_9_gram5_run64 :=
  run_from_eq row11133Orientation.signs 32 39 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b24321303210a2b5b2a542632163b24321303210a2b5b2a542632163b2433210a2b5b2a542632163b2433260a2b54263b243603232602140b3989364406360326031 box11133_9_gram5_run0_eq (run_from_eq row11133Orientation.signs 32 7 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b243 box11133_9_gram5_run32_eq (box11133_9_gram5_run64_eq))

def box11133_9_gram5 : Tree 12 := .close 71 0xb29692b4b694b9834263b643b652b34292412130321093b8b2a542632163b2439143b34221303210a2b5b2a532b44263216321303210a2b5b2a532b442632163b24321303210a2b5b2a52163b24321303210a2b5b2a542632163b24321303210a2b5b2a542632163b2433210a2b5b2a542632163b2433260a2b54263b243603232602140b3989364406360326031
private theorem box11133_9_gram5_checked : box11133_9_gram5.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram5_run (by decide +kernel)

private def box11133_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram4_right.bind (run row11133Orientation.signs 1 0x6031))).map Grid.toRows)
private def box11133_9_gram6_run0 : Option (Grid 12) := box11133_9_gram6_run0Rows.map Grid.ofRows
private theorem box11133_9_gram6_run0_eq : (box11133_9_gram4_right.bind (run row11133Orientation.signs 1 0x6031)) = box11133_9_gram6_run0 := by decide +kernel

private theorem box11133_9_gram6_run : box11133_9_gram4_right.bind (run row11133Orientation.signs 1 0x6031) = box11133_9_gram6_run0 :=
  box11133_9_gram6_run0_eq

private def box11133_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram6_run0 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11133_9_gram6_left : Option (Grid 12) := box11133_9_gram6_leftRows.map Grid.ofRows
private theorem box11133_9_gram6_left_eq : splitChild? row11133Orientation.signs box11133_9_gram6_run0 0 0 3 4 (43281190780066) false = box11133_9_gram6_left := by decide +kernel

private def box11133_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram6_run0 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11133_9_gram6_right : Option (Grid 12) := box11133_9_gram6_rightRows.map Grid.ofRows
private theorem box11133_9_gram6_right_eq : splitChild? row11133Orientation.signs box11133_9_gram6_run0 0 0 3 4 (43281190780066) true = box11133_9_gram6_right := by decide +kernel

private def box11133_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram6_left.bind (run row11133Orientation.signs 32 0x32b8b398b29892b682b6b2a5b694869484b3b983b943b64386438243b652b34232608230b398a2b584934263b943b243b34260313260b3989364614360434031))).map Grid.toRows)
private def box11133_9_gram7_run0 : Option (Grid 12) := box11133_9_gram7_run0Rows.map Grid.ofRows
private theorem box11133_9_gram7_run0_eq : (box11133_9_gram6_left.bind (run row11133Orientation.signs 32 0x32b8b398b29892b682b6b2a5b694869484b3b983b943b64386438243b652b34232608230b398a2b584934263b943b243b34260313260b3989364614360434031)) = box11133_9_gram7_run0 := by decide +kernel

private theorem box11133_9_gram7_run : box11133_9_gram6_left.bind (run row11133Orientation.signs 32 0x32b8b398b29892b682b6b2a5b694869484b3b983b943b64386438243b652b34232608230b398a2b584934263b943b243b34260313260b3989364614360434031) = box11133_9_gram7_run0 :=
  box11133_9_gram7_run0_eq

def box11133_9_gram7 : Tree 12 := .close 32 0x32b8b398b29892b682b6b2a5b694869484b3b983b943b64386438243b652b34232608230b398a2b584934263b943b243b34260313260b3989364614360434031
private theorem box11133_9_gram7_checked : box11133_9_gram7.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram7_run (by decide +kernel)

private def box11133_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram6_right.bind (run row11133Orientation.signs 7 0xb398b943b3423240b39893644031))).map Grid.toRows)
private def box11133_9_gram8_run0 : Option (Grid 12) := box11133_9_gram8_run0Rows.map Grid.ofRows
private theorem box11133_9_gram8_run0_eq : (box11133_9_gram6_right.bind (run row11133Orientation.signs 7 0xb398b943b3423240b39893644031)) = box11133_9_gram8_run0 := by decide +kernel

private theorem box11133_9_gram8_run : box11133_9_gram6_right.bind (run row11133Orientation.signs 7 0xb398b943b3423240b39893644031) = box11133_9_gram8_run0 :=
  box11133_9_gram8_run0_eq

def box11133_9_gram8 : Tree 12 := .close 7 0xb398b943b3423240b39893644031
private theorem box11133_9_gram8_checked : box11133_9_gram8.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram8_run (by decide +kernel)

def box11133_9_gram6 : Tree 12 := .split 1 0x6031 3 4 (43281190780066) box11133_9_gram7 box11133_9_gram8
private theorem box11133_9_gram6_checked : box11133_9_gram6.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram6_run box11133_9_gram6_left_eq box11133_9_gram6_right_eq box11133_9_gram7_checked box11133_9_gram8_checked

def box11133_9_gram4 : Tree 12 := .split 2 0x32404031 3 6 (45879812166003) box11133_9_gram5 box11133_9_gram6
private theorem box11133_9_gram4_checked : box11133_9_gram4.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram3_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram4_run box11133_9_gram4_left_eq box11133_9_gram4_right_eq box11133_9_gram5_checked box11133_9_gram6_checked

private def box11133_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031))).map Grid.toRows)
private def box11133_9_gram9_run0 : Option (Grid 12) := box11133_9_gram9_run0Rows.map Grid.ofRows
private theorem box11133_9_gram9_run0_eq : (box11133_9_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031)) = box11133_9_gram9_run0 := by decide +kernel

private theorem box11133_9_gram9_run : box11133_9_gram3_right.bind (run row11133Orientation.signs 5 0xb043b3423240a3424031) = box11133_9_gram9_run0 :=
  box11133_9_gram9_run0_eq

private def box11133_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram9_run0 0 0 3 6 (45879812166003) false).map Grid.toRows)
private def box11133_9_gram9_left : Option (Grid 12) := box11133_9_gram9_leftRows.map Grid.ofRows
private theorem box11133_9_gram9_left_eq : splitChild? row11133Orientation.signs box11133_9_gram9_run0 0 0 3 6 (45879812166003) false = box11133_9_gram9_left := by decide +kernel

private def box11133_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram9_run0 0 0 3 6 (45879812166003) true).map Grid.toRows)
private def box11133_9_gram9_right : Option (Grid 12) := box11133_9_gram9_rightRows.map Grid.ofRows
private theorem box11133_9_gram9_right_eq : splitChild? row11133Orientation.signs box11133_9_gram9_run0 0 0 3 6 (45879812166003) true = box11133_9_gram9_right := by decide +kernel

private def box11133_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram9_left.bind (run row11133Orientation.signs 2 0xb3989364))).map Grid.toRows)
private def box11133_9_gram10_run0 : Option (Grid 12) := box11133_9_gram10_run0Rows.map Grid.ofRows
private theorem box11133_9_gram10_run0_eq : (box11133_9_gram9_left.bind (run row11133Orientation.signs 2 0xb3989364)) = box11133_9_gram10_run0 := by decide +kernel

private theorem box11133_9_gram10_run : box11133_9_gram9_left.bind (run row11133Orientation.signs 2 0xb3989364) = box11133_9_gram10_run0 :=
  box11133_9_gram10_run0_eq

private def box11133_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram10_run0 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11133_9_gram10_left : Option (Grid 12) := box11133_9_gram10_leftRows.map Grid.ofRows
private theorem box11133_9_gram10_left_eq : splitChild? row11133Orientation.signs box11133_9_gram10_run0 0 0 3 4 (83208758616372) false = box11133_9_gram10_left := by decide +kernel

private def box11133_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram10_run0 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11133_9_gram10_right : Option (Grid 12) := box11133_9_gram10_rightRows.map Grid.ofRows
private theorem box11133_9_gram10_right_eq : splitChild? row11133Orientation.signs box11133_9_gram10_run0 0 0 3 4 (83208758616372) true = box11133_9_gram10_right := by decide +kernel

private def box11133_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram10_left.bind (run row11133Orientation.signs 18 0xb964b983b643b342b632b2403240b398b2a59364a27372634263b643b043b34240313240))).map Grid.toRows)
private def box11133_9_gram11_run0 : Option (Grid 12) := box11133_9_gram11_run0Rows.map Grid.ofRows
private theorem box11133_9_gram11_run0_eq : (box11133_9_gram10_left.bind (run row11133Orientation.signs 18 0xb964b983b643b342b632b2403240b398b2a59364a27372634263b643b043b34240313240)) = box11133_9_gram11_run0 := by decide +kernel

private theorem box11133_9_gram11_run : box11133_9_gram10_left.bind (run row11133Orientation.signs 18 0xb964b983b643b342b632b2403240b398b2a59364a27372634263b643b043b34240313240) = box11133_9_gram11_run0 :=
  box11133_9_gram11_run0_eq

def box11133_9_gram11 : Tree 12 := .close 18 0xb964b983b643b342b632b2403240b398b2a59364a27372634263b643b043b34240313240
private theorem box11133_9_gram11_checked : box11133_9_gram11.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram11_run (by decide +kernel)

private def box11133_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram10_right.bind (run row11133Orientation.signs 18 0xa673a643a3b2b398a253b943b2435362b342324053bab398b2a59364a2737263a3424031))).map Grid.toRows)
private def box11133_9_gram12_run0 : Option (Grid 12) := box11133_9_gram12_run0Rows.map Grid.ofRows
private theorem box11133_9_gram12_run0_eq : (box11133_9_gram10_right.bind (run row11133Orientation.signs 18 0xa673a643a3b2b398a253b943b2435362b342324053bab398b2a59364a2737263a3424031)) = box11133_9_gram12_run0 := by decide +kernel

private theorem box11133_9_gram12_run : box11133_9_gram10_right.bind (run row11133Orientation.signs 18 0xa673a643a3b2b398a253b943b2435362b342324053bab398b2a59364a2737263a3424031) = box11133_9_gram12_run0 :=
  box11133_9_gram12_run0_eq

def box11133_9_gram12 : Tree 12 := .close 18 0xa673a643a3b2b398a253b943b2435362b342324053bab398b2a59364a2737263a3424031
private theorem box11133_9_gram12_checked : box11133_9_gram12.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram10_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram12_run (by decide +kernel)

def box11133_9_gram10 : Tree 12 := .split 2 0xb3989364 3 4 (83208758616372) box11133_9_gram11 box11133_9_gram12
private theorem box11133_9_gram10_checked : box11133_9_gram10.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram10_run box11133_9_gram10_left_eq box11133_9_gram10_right_eq box11133_9_gram11_checked box11133_9_gram12_checked

private theorem box11133_9_gram13_run : box11133_9_gram9_right.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram9_right :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram9_right

private def box11133_9_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram9_right 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11133_9_gram13_left : Option (Grid 12) := box11133_9_gram13_leftRows.map Grid.ofRows
private theorem box11133_9_gram13_left_eq : splitChild? row11133Orientation.signs box11133_9_gram9_right 0 0 3 4 (83208758616372) false = box11133_9_gram13_left := by decide +kernel

private def box11133_9_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram9_right 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11133_9_gram13_right : Option (Grid 12) := box11133_9_gram13_rightRows.map Grid.ofRows
private theorem box11133_9_gram13_right_eq : splitChild? row11133Orientation.signs box11133_9_gram9_right 0 0 3 4 (83208758616372) true = box11133_9_gram13_right := by decide +kernel

private def box11133_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram13_left.bind (run row11133Orientation.signs 12 0x84968694864384b08493b043b342b0423240b39893644031))).map Grid.toRows)
private def box11133_9_gram14_run0 : Option (Grid 12) := box11133_9_gram14_run0Rows.map Grid.ofRows
private theorem box11133_9_gram14_run0_eq : (box11133_9_gram13_left.bind (run row11133Orientation.signs 12 0x84968694864384b08493b043b342b0423240b39893644031)) = box11133_9_gram14_run0 := by decide +kernel

private theorem box11133_9_gram14_run : box11133_9_gram13_left.bind (run row11133Orientation.signs 12 0x84968694864384b08493b043b342b0423240b39893644031) = box11133_9_gram14_run0 :=
  box11133_9_gram14_run0_eq

def box11133_9_gram14 : Tree 12 := .close 12 0x84968694864384b08493b043b342b0423240b39893644031
private theorem box11133_9_gram14_checked : box11133_9_gram14.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram13_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram14_run (by decide +kernel)

private def box11133_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram13_right.bind (run row11133Orientation.signs 25 0xb084b0438043b0428490b398b9a79062b742743260323240b2a5936492647463a26372634263a64392439362a34240313240))).map Grid.toRows)
private def box11133_9_gram15_run0 : Option (Grid 12) := box11133_9_gram15_run0Rows.map Grid.ofRows
private theorem box11133_9_gram15_run0_eq : (box11133_9_gram13_right.bind (run row11133Orientation.signs 25 0xb084b0438043b0428490b398b9a79062b742743260323240b2a5936492647463a26372634263a64392439362a34240313240)) = box11133_9_gram15_run0 := by decide +kernel

private theorem box11133_9_gram15_run : box11133_9_gram13_right.bind (run row11133Orientation.signs 25 0xb084b0438043b0428490b398b9a79062b742743260323240b2a5936492647463a26372634263a64392439362a34240313240) = box11133_9_gram15_run0 :=
  box11133_9_gram15_run0_eq

def box11133_9_gram15 : Tree 12 := .close 25 0xb084b0438043b0428490b398b9a79062b742743260323240b2a5936492647463a26372634263a64392439362a34240313240
private theorem box11133_9_gram15_checked : box11133_9_gram15.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram13_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram15_run (by decide +kernel)

def box11133_9_gram13 : Tree 12 := .split 0 0x0 3 4 (83208758616372) box11133_9_gram14 box11133_9_gram15
private theorem box11133_9_gram13_checked : box11133_9_gram13.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram13_run box11133_9_gram13_left_eq box11133_9_gram13_right_eq box11133_9_gram14_checked box11133_9_gram15_checked

def box11133_9_gram9 : Tree 12 := .split 5 0xb043b3423240a3424031 3 6 (45879812166003) box11133_9_gram10 box11133_9_gram13
private theorem box11133_9_gram9_checked : box11133_9_gram9.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram9_run box11133_9_gram9_left_eq box11133_9_gram9_right_eq box11133_9_gram10_checked box11133_9_gram13_checked

def box11133_9_gram3 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11133_9_gram4 box11133_9_gram9
private theorem box11133_9_gram3_checked : box11133_9_gram3.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram3_run box11133_9_gram3_left_eq box11133_9_gram3_right_eq box11133_9_gram4_checked box11133_9_gram9_checked

private theorem box11133_9_gram16_run : box11133_9_gram2_right.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram2_right :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram2_right

private def box11133_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram2_right 0 0 3 4 (63244974698219) false).map Grid.toRows)
private def box11133_9_gram16_left : Option (Grid 12) := box11133_9_gram16_leftRows.map Grid.ofRows
private theorem box11133_9_gram16_left_eq : splitChild? row11133Orientation.signs box11133_9_gram2_right 0 0 3 4 (63244974698219) false = box11133_9_gram16_left := by decide +kernel

private def box11133_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram2_right 0 0 3 4 (63244974698219) true).map Grid.toRows)
private def box11133_9_gram16_right : Option (Grid 12) := box11133_9_gram16_rightRows.map Grid.ofRows
private theorem box11133_9_gram16_right_eq : splitChild? row11133Orientation.signs box11133_9_gram2_right 0 0 3 4 (63244974698219) true = box11133_9_gram16_right := by decide +kernel

private theorem box11133_9_gram17_run : box11133_9_gram16_left.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram16_left :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram16_left

private def box11133_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram16_left 0 0 3 6 (91004622774181) false).map Grid.toRows)
private def box11133_9_gram17_left : Option (Grid 12) := box11133_9_gram17_leftRows.map Grid.ofRows
private theorem box11133_9_gram17_left_eq : splitChild? row11133Orientation.signs box11133_9_gram16_left 0 0 3 6 (91004622774181) false = box11133_9_gram17_left := by decide +kernel

private def box11133_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram16_left 0 0 3 6 (91004622774181) true).map Grid.toRows)
private def box11133_9_gram17_right : Option (Grid 12) := box11133_9_gram17_rightRows.map Grid.ofRows
private theorem box11133_9_gram17_right_eq : splitChild? row11133Orientation.signs box11133_9_gram16_left 0 0 3 6 (91004622774181) true = box11133_9_gram17_right := by decide +kernel

private theorem box11133_9_gram18_run : box11133_9_gram17_left.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram17_left :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram17_left

private def box11133_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram17_left 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11133_9_gram18_left : Option (Grid 12) := box11133_9_gram18_leftRows.map Grid.ofRows
private theorem box11133_9_gram18_left_eq : splitChild? row11133Orientation.signs box11133_9_gram17_left 0 0 3 4 (43281190780066) false = box11133_9_gram18_left := by decide +kernel

private def box11133_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram17_left 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11133_9_gram18_right : Option (Grid 12) := box11133_9_gram18_rightRows.map Grid.ofRows
private theorem box11133_9_gram18_right_eq : splitChild? row11133Orientation.signs box11133_9_gram17_left 0 0 3 4 (43281190780066) true = box11133_9_gram18_right := by decide +kernel

private def box11133_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram18_left.bind (run row11133Orientation.signs 4 0xb342324081434031))).map Grid.toRows)
private def box11133_9_gram19_run0 : Option (Grid 12) := box11133_9_gram19_run0Rows.map Grid.ofRows
private theorem box11133_9_gram19_run0_eq : (box11133_9_gram18_left.bind (run row11133Orientation.signs 4 0xb342324081434031)) = box11133_9_gram19_run0 := by decide +kernel

private theorem box11133_9_gram19_run : box11133_9_gram18_left.bind (run row11133Orientation.signs 4 0xb342324081434031) = box11133_9_gram19_run0 :=
  box11133_9_gram19_run0_eq

private def box11133_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram19_run0 0 0 3 6 (79723420122136) false).map Grid.toRows)
private def box11133_9_gram19_left : Option (Grid 12) := box11133_9_gram19_leftRows.map Grid.ofRows
private theorem box11133_9_gram19_left_eq : splitChild? row11133Orientation.signs box11133_9_gram19_run0 0 0 3 6 (79723420122136) false = box11133_9_gram19_left := by decide +kernel

private def box11133_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram19_run0 0 0 3 6 (79723420122136) true).map Grid.toRows)
private def box11133_9_gram19_right : Option (Grid 12) := box11133_9_gram19_rightRows.map Grid.ofRows
private theorem box11133_9_gram19_right_eq : splitChild? row11133Orientation.signs box11133_9_gram19_run0 0 0 3 6 (79723420122136) true = box11133_9_gram19_right := by decide +kernel

private def box11133_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram19_left.bind (run row11133Orientation.signs 8 0x632032b4b3846031b3988493b9439364))).map Grid.toRows)
private def box11133_9_gram20_run0 : Option (Grid 12) := box11133_9_gram20_run0Rows.map Grid.ofRows
private theorem box11133_9_gram20_run0_eq : (box11133_9_gram19_left.bind (run row11133Orientation.signs 8 0x632032b4b3846031b3988493b9439364)) = box11133_9_gram20_run0 := by decide +kernel

private theorem box11133_9_gram20_run : box11133_9_gram19_left.bind (run row11133Orientation.signs 8 0x632032b4b3846031b3988493b9439364) = box11133_9_gram20_run0 :=
  box11133_9_gram20_run0_eq

def box11133_9_gram20 : Tree 12 := .close 8 0x632032b4b3846031b3988493b9439364
private theorem box11133_9_gram20_checked : box11133_9_gram20.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram19_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram20_run (by decide +kernel)

private def box11133_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram19_right.bind (run row11133Orientation.signs 19 0xb194916491b3b983b342b142b13261323261213032b4b384b183b243b143b3988493b9439364))).map Grid.toRows)
private def box11133_9_gram21_run0 : Option (Grid 12) := box11133_9_gram21_run0Rows.map Grid.ofRows
private theorem box11133_9_gram21_run0_eq : (box11133_9_gram19_right.bind (run row11133Orientation.signs 19 0xb194916491b3b983b342b142b13261323261213032b4b384b183b243b143b3988493b9439364)) = box11133_9_gram21_run0 := by decide +kernel

private theorem box11133_9_gram21_run : box11133_9_gram19_right.bind (run row11133Orientation.signs 19 0xb194916491b3b983b342b142b13261323261213032b4b384b183b243b143b3988493b9439364) = box11133_9_gram21_run0 :=
  box11133_9_gram21_run0_eq

def box11133_9_gram21 : Tree 12 := .close 19 0xb194916491b3b983b342b142b13261323261213032b4b384b183b243b143b3988493b9439364
private theorem box11133_9_gram21_checked : box11133_9_gram21.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram21_run (by decide +kernel)

def box11133_9_gram19 : Tree 12 := .split 4 0xb342324081434031 3 6 (79723420122136) box11133_9_gram20 box11133_9_gram21
private theorem box11133_9_gram19_checked : box11133_9_gram19.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram19_run box11133_9_gram19_left_eq box11133_9_gram19_right_eq box11133_9_gram20_checked box11133_9_gram21_checked

private def box11133_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram18_right.bind (run row11133Orientation.signs 16 0x432032bab398a2b5b2a5b943b243a342b398a2b5b943b243b342324093644031))).map Grid.toRows)
private def box11133_9_gram22_run0 : Option (Grid 12) := box11133_9_gram22_run0Rows.map Grid.ofRows
private theorem box11133_9_gram22_run0_eq : (box11133_9_gram18_right.bind (run row11133Orientation.signs 16 0x432032bab398a2b5b2a5b943b243a342b398a2b5b943b243b342324093644031)) = box11133_9_gram22_run0 := by decide +kernel

private theorem box11133_9_gram22_run : box11133_9_gram18_right.bind (run row11133Orientation.signs 16 0x432032bab398a2b5b2a5b943b243a342b398a2b5b943b243b342324093644031) = box11133_9_gram22_run0 :=
  box11133_9_gram22_run0_eq

def box11133_9_gram22 : Tree 12 := .close 16 0x432032bab398a2b5b2a5b943b243a342b398a2b5b943b243b342324093644031
private theorem box11133_9_gram22_checked : box11133_9_gram22.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram22_run (by decide +kernel)

def box11133_9_gram18 : Tree 12 := .split 0 0x0 3 4 (43281190780066) box11133_9_gram19 box11133_9_gram22
private theorem box11133_9_gram18_checked : box11133_9_gram18.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram18_run box11133_9_gram18_left_eq box11133_9_gram18_right_eq box11133_9_gram19_checked box11133_9_gram22_checked

private theorem box11133_9_gram23_run : box11133_9_gram17_right.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram17_right :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram17_right

private def box11133_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram17_right 0 0 3 4 (43281190780066) false).map Grid.toRows)
private def box11133_9_gram23_left : Option (Grid 12) := box11133_9_gram23_leftRows.map Grid.ofRows
private theorem box11133_9_gram23_left_eq : splitChild? row11133Orientation.signs box11133_9_gram17_right 0 0 3 4 (43281190780066) false = box11133_9_gram23_left := by decide +kernel

private def box11133_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram17_right 0 0 3 4 (43281190780066) true).map Grid.toRows)
private def box11133_9_gram23_right : Option (Grid 12) := box11133_9_gram23_rightRows.map Grid.ofRows
private theorem box11133_9_gram23_right_eq : splitChild? row11133Orientation.signs box11133_9_gram17_right 0 0 3 4 (43281190780066) true = box11133_9_gram23_right := by decide +kernel

private def box11133_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram23_left.bind (run row11133Orientation.signs 4 0xb342324090414031))).map Grid.toRows)
private def box11133_9_gram24_run0 : Option (Grid 12) := box11133_9_gram24_run0Rows.map Grid.ofRows
private theorem box11133_9_gram24_run0_eq : (box11133_9_gram23_left.bind (run row11133Orientation.signs 4 0xb342324090414031)) = box11133_9_gram24_run0 := by decide +kernel

private theorem box11133_9_gram24_run : box11133_9_gram23_left.bind (run row11133Orientation.signs 4 0xb342324090414031) = box11133_9_gram24_run0 :=
  box11133_9_gram24_run0_eq

private def box11133_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram24_run0 0 0 3 6 (102285825426226) false).map Grid.toRows)
private def box11133_9_gram24_left : Option (Grid 12) := box11133_9_gram24_leftRows.map Grid.ofRows
private theorem box11133_9_gram24_left_eq : splitChild? row11133Orientation.signs box11133_9_gram24_run0 0 0 3 6 (102285825426226) false = box11133_9_gram24_left := by decide +kernel

private def box11133_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram24_run0 0 0 3 6 (102285825426226) true).map Grid.toRows)
private def box11133_9_gram24_right : Option (Grid 12) := box11133_9_gram24_rightRows.map Grid.ofRows
private theorem box11133_9_gram24_right_eq : splitChild? row11133Orientation.signs box11133_9_gram24_run0 0 0 3 6 (102285825426226) true = box11133_9_gram24_right := by decide +kernel

private def box11133_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram24_left.bind (run row11133Orientation.signs 19 0xb43232612130b398b2a532b4b943b398a2b5b2a5b943b243b398a2b5b943b243b398b9439364))).map Grid.toRows)
private def box11133_9_gram25_run0 : Option (Grid 12) := box11133_9_gram25_run0Rows.map Grid.ofRows
private theorem box11133_9_gram25_run0_eq : (box11133_9_gram24_left.bind (run row11133Orientation.signs 19 0xb43232612130b398b2a532b4b943b398a2b5b2a5b943b243b398a2b5b943b243b398b9439364)) = box11133_9_gram25_run0 := by decide +kernel

private theorem box11133_9_gram25_run : box11133_9_gram24_left.bind (run row11133Orientation.signs 19 0xb43232612130b398b2a532b4b943b398a2b5b2a5b943b243b398a2b5b943b243b398b9439364) = box11133_9_gram25_run0 :=
  box11133_9_gram25_run0_eq

def box11133_9_gram25 : Tree 12 := .close 19 0xb43232612130b398b2a532b4b943b398a2b5b2a5b943b243b398a2b5b943b243b398b9439364
private theorem box11133_9_gram25_checked : box11133_9_gram25.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram25_run (by decide +kernel)

private def box11133_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram24_right.bind (run row11133Orientation.signs 7 0x956292437432a37693647263a643))).map Grid.toRows)
private def box11133_9_gram26_run0 : Option (Grid 12) := box11133_9_gram26_run0Rows.map Grid.ofRows
private theorem box11133_9_gram26_run0_eq : (box11133_9_gram24_right.bind (run row11133Orientation.signs 7 0x956292437432a37693647263a643)) = box11133_9_gram26_run0 := by decide +kernel

private theorem box11133_9_gram26_run : box11133_9_gram24_right.bind (run row11133Orientation.signs 7 0x956292437432a37693647263a643) = box11133_9_gram26_run0 :=
  box11133_9_gram26_run0_eq

private def box11133_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram26_run0 0 0 3 4 (33299298820990) false).map Grid.toRows)
private def box11133_9_gram26_left : Option (Grid 12) := box11133_9_gram26_leftRows.map Grid.ofRows
private theorem box11133_9_gram26_left_eq : splitChild? row11133Orientation.signs box11133_9_gram26_run0 0 0 3 4 (33299298820990) false = box11133_9_gram26_left := by decide +kernel

private def box11133_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram26_run0 0 0 3 4 (33299298820990) true).map Grid.toRows)
private def box11133_9_gram26_right : Option (Grid 12) := box11133_9_gram26_rightRows.map Grid.ofRows
private theorem box11133_9_gram26_right_eq : splitChild? row11133Orientation.signs box11133_9_gram26_run0 0 0 3 4 (33299298820990) true = box11133_9_gram26_right := by decide +kernel

private def box11133_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram26_left.bind (run row11133Orientation.signs 21 0xb45354a25362b3426532b432543232614230213053baa397a2b532b4b3848493b2435362b3989364b943))).map Grid.toRows)
private def box11133_9_gram27_run0 : Option (Grid 12) := box11133_9_gram27_run0Rows.map Grid.ofRows
private theorem box11133_9_gram27_run0_eq : (box11133_9_gram26_left.bind (run row11133Orientation.signs 21 0xb45354a25362b3426532b432543232614230213053baa397a2b532b4b3848493b2435362b3989364b943)) = box11133_9_gram27_run0 := by decide +kernel

private theorem box11133_9_gram27_run : box11133_9_gram26_left.bind (run row11133Orientation.signs 21 0xb45354a25362b3426532b432543232614230213053baa397a2b532b4b3848493b2435362b3989364b943) = box11133_9_gram27_run0 :=
  box11133_9_gram27_run0_eq

def box11133_9_gram27 : Tree 12 := .close 21 0xb45354a25362b3426532b432543232614230213053baa397a2b532b4b3848493b2435362b3989364b943
private theorem box11133_9_gram27_checked : box11133_9_gram27.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram27_run (by decide +kernel)

private def box11133_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram26_right.bind (run row11133Orientation.signs 32 0xb084b05484b354a38493b4835463b043804353625062b3426532543232406520532053bab398a3975097976493643264849374637063b94390436043b34240313240))).map Grid.toRows)
private def box11133_9_gram28_run0 : Option (Grid 12) := box11133_9_gram28_run0Rows.map Grid.ofRows
private theorem box11133_9_gram28_run0_eq : (box11133_9_gram26_right.bind (run row11133Orientation.signs 32 0xb084b05484b354a38493b4835463b043804353625062b3426532543232406520532053bab398a3975097976493643264849374637063b94390436043b34240313240)) = box11133_9_gram28_run0 := by decide +kernel

private def box11133_9_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram28_run0.bind (run row11133Orientation.signs 1 0xb084))).map Grid.toRows)
private def box11133_9_gram28_run32 : Option (Grid 12) := box11133_9_gram28_run32Rows.map Grid.ofRows
private theorem box11133_9_gram28_run32_eq : (box11133_9_gram28_run0.bind (run row11133Orientation.signs 1 0xb084)) = box11133_9_gram28_run32 := by decide +kernel

private theorem box11133_9_gram28_run : box11133_9_gram26_right.bind (run row11133Orientation.signs 33 0xb084b05484b354a38493b4835463b043804353625062b3426532543232406520532053bab398a3975097976493643264849374637063b94390436043b34240313240) = box11133_9_gram28_run32 :=
  run_from_eq row11133Orientation.signs 32 1 0xb084b05484b354a38493b4835463b043804353625062b3426532543232406520532053bab398a3975097976493643264849374637063b94390436043b34240313240 box11133_9_gram28_run0_eq (box11133_9_gram28_run32_eq)

def box11133_9_gram28 : Tree 12 := .close 33 0xb084b05484b354a38493b4835463b043804353625062b3426532543232406520532053bab398a3975097976493643264849374637063b94390436043b34240313240
private theorem box11133_9_gram28_checked : box11133_9_gram28.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram28_run (by decide +kernel)

def box11133_9_gram26 : Tree 12 := .split 7 0x956292437432a37693647263a643 3 4 (33299298820990) box11133_9_gram27 box11133_9_gram28
private theorem box11133_9_gram26_checked : box11133_9_gram26.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram26_run box11133_9_gram26_left_eq box11133_9_gram26_right_eq box11133_9_gram27_checked box11133_9_gram28_checked

def box11133_9_gram24 : Tree 12 := .split 4 0xb342324090414031 3 6 (102285825426226) box11133_9_gram25 box11133_9_gram26
private theorem box11133_9_gram24_checked : box11133_9_gram24.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram23_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram24_run box11133_9_gram24_left_eq box11133_9_gram24_right_eq box11133_9_gram25_checked box11133_9_gram26_checked

private def box11133_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram23_right.bind (run row11133Orientation.signs 31 0xa3b2a342b2403240b398b098b9a7a2b5b2a5a964b983a673a643a3729062b742a342b042604274326032a2b572634263b2439243b043b342324093644031))).map Grid.toRows)
private def box11133_9_gram29_run0 : Option (Grid 12) := box11133_9_gram29_run0Rows.map Grid.ofRows
private theorem box11133_9_gram29_run0_eq : (box11133_9_gram23_right.bind (run row11133Orientation.signs 31 0xa3b2a342b2403240b398b098b9a7a2b5b2a5a964b983a673a643a3729062b742a342b042604274326032a2b572634263b2439243b043b342324093644031)) = box11133_9_gram29_run0 := by decide +kernel

private theorem box11133_9_gram29_run : box11133_9_gram23_right.bind (run row11133Orientation.signs 31 0xa3b2a342b2403240b398b098b9a7a2b5b2a5a964b983a673a643a3729062b742a342b042604274326032a2b572634263b2439243b043b342324093644031) = box11133_9_gram29_run0 :=
  box11133_9_gram29_run0_eq

def box11133_9_gram29 : Tree 12 := .close 31 0xa3b2a342b2403240b398b098b9a7a2b5b2a5a964b983a673a643a3729062b742a342b042604274326032a2b572634263b2439243b043b342324093644031
private theorem box11133_9_gram29_checked : box11133_9_gram29.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram29_run (by decide +kernel)

def box11133_9_gram23 : Tree 12 := .split 0 0x0 3 4 (43281190780066) box11133_9_gram24 box11133_9_gram29
private theorem box11133_9_gram23_checked : box11133_9_gram23.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram23_run box11133_9_gram23_left_eq box11133_9_gram23_right_eq box11133_9_gram24_checked box11133_9_gram29_checked

def box11133_9_gram17 : Tree 12 := .split 0 0x0 3 6 (91004622774181) box11133_9_gram18 box11133_9_gram23
private theorem box11133_9_gram17_checked : box11133_9_gram17.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram17_run box11133_9_gram17_left_eq box11133_9_gram17_right_eq box11133_9_gram18_checked box11133_9_gram23_checked

private def box11133_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram16_right.bind (run row11133Orientation.signs 4 0x9243324093644031))).map Grid.toRows)
private def box11133_9_gram30_run0 : Option (Grid 12) := box11133_9_gram30_run0Rows.map Grid.ofRows
private theorem box11133_9_gram30_run0_eq : (box11133_9_gram16_right.bind (run row11133Orientation.signs 4 0x9243324093644031)) = box11133_9_gram30_run0 := by decide +kernel

private theorem box11133_9_gram30_run : box11133_9_gram16_right.bind (run row11133Orientation.signs 4 0x9243324093644031) = box11133_9_gram30_run0 :=
  box11133_9_gram30_run0_eq

private def box11133_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram30_run0 0 0 3 6 (91004622774181) false).map Grid.toRows)
private def box11133_9_gram30_left : Option (Grid 12) := box11133_9_gram30_leftRows.map Grid.ofRows
private theorem box11133_9_gram30_left_eq : splitChild? row11133Orientation.signs box11133_9_gram30_run0 0 0 3 6 (91004622774181) false = box11133_9_gram30_left := by decide +kernel

private def box11133_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram30_run0 0 0 3 6 (91004622774181) true).map Grid.toRows)
private def box11133_9_gram30_right : Option (Grid 12) := box11133_9_gram30_rightRows.map Grid.ofRows
private theorem box11133_9_gram30_right_eq : splitChild? row11133Orientation.signs box11133_9_gram30_run0 0 0 3 6 (91004622774181) true = box11133_9_gram30_right := by decide +kernel

private def box11133_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram30_left.bind (run row11133Orientation.signs 17 0x904393b8b9a793629062b742b3429264726342637462604260323240743072634263))).map Grid.toRows)
private def box11133_9_gram31_run0 : Option (Grid 12) := box11133_9_gram31_run0Rows.map Grid.ofRows
private theorem box11133_9_gram31_run0_eq : (box11133_9_gram30_left.bind (run row11133Orientation.signs 17 0x904393b8b9a793629062b742b3429264726342637462604260323240743072634263)) = box11133_9_gram31_run0 := by decide +kernel

private theorem box11133_9_gram31_run : box11133_9_gram30_left.bind (run row11133Orientation.signs 17 0x904393b8b9a793629062b742b3429264726342637462604260323240743072634263) = box11133_9_gram31_run0 :=
  box11133_9_gram31_run0_eq

private def box11133_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram31_run0 0 0 3 4 (83208758616372) false).map Grid.toRows)
private def box11133_9_gram31_left : Option (Grid 12) := box11133_9_gram31_leftRows.map Grid.ofRows
private theorem box11133_9_gram31_left_eq : splitChild? row11133Orientation.signs box11133_9_gram31_run0 0 0 3 4 (83208758616372) false = box11133_9_gram31_left := by decide +kernel

private def box11133_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram31_run0 0 0 3 4 (83208758616372) true).map Grid.toRows)
private def box11133_9_gram31_right : Option (Grid 12) := box11133_9_gram31_rightRows.map Grid.ofRows
private theorem box11133_9_gram31_right_eq : splitChild? row11133Orientation.signs box11133_9_gram31_run0 0 0 3 4 (83208758616372) true = box11133_9_gram31_right := by decide +kernel

private def box11133_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram31_left.bind (run row11133Orientation.signs 23 0xb084b483b0438043b342b04284903240b398b9a7b2a593644263a243b04380439062b74274326032403184903240))).map Grid.toRows)
private def box11133_9_gram32_run0 : Option (Grid 12) := box11133_9_gram32_run0Rows.map Grid.ofRows
private theorem box11133_9_gram32_run0_eq : (box11133_9_gram31_left.bind (run row11133Orientation.signs 23 0xb084b483b0438043b342b04284903240b398b9a7b2a593644263a243b04380439062b74274326032403184903240)) = box11133_9_gram32_run0 := by decide +kernel

private theorem box11133_9_gram32_run : box11133_9_gram31_left.bind (run row11133Orientation.signs 23 0xb084b483b0438043b342b04284903240b398b9a7b2a593644263a243b04380439062b74274326032403184903240) = box11133_9_gram32_run0 :=
  box11133_9_gram32_run0_eq

def box11133_9_gram32 : Tree 12 := .close 23 0xb084b483b0438043b342b04284903240b398b9a7b2a593644263a243b04380439062b74274326032403184903240
private theorem box11133_9_gram32_checked : box11133_9_gram32.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram32_run (by decide +kernel)

private def box11133_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram31_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_9_gram33_run0 : Option (Grid 12) := box11133_9_gram33_run0Rows.map Grid.ofRows
private theorem box11133_9_gram33_run0_eq : (box11133_9_gram31_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_9_gram33_run0 := by decide +kernel

private theorem box11133_9_gram33_run : box11133_9_gram31_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_9_gram33_run0 :=
  box11133_9_gram33_run0_eq

def box11133_9_gram33 : Tree 12 := .close 3 0x432032644031
private theorem box11133_9_gram33_checked : box11133_9_gram33.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram33_run (by decide +kernel)

def box11133_9_gram31 : Tree 12 := .split 17 0x904393b8b9a793629062b742b3429264726342637462604260323240743072634263 3 4 (83208758616372) box11133_9_gram32 box11133_9_gram33
private theorem box11133_9_gram31_checked : box11133_9_gram31.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram30_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram31_run box11133_9_gram31_left_eq box11133_9_gram31_right_eq box11133_9_gram32_checked box11133_9_gram33_checked

private def box11133_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram30_right.bind (run row11133Orientation.signs 4 0x3120326421434362))).map Grid.toRows)
private def box11133_9_gram34_run0 : Option (Grid 12) := box11133_9_gram34_run0Rows.map Grid.ofRows
private theorem box11133_9_gram34_run0_eq : (box11133_9_gram30_right.bind (run row11133Orientation.signs 4 0x3120326421434362)) = box11133_9_gram34_run0 := by decide +kernel

private theorem box11133_9_gram34_run : box11133_9_gram30_right.bind (run row11133Orientation.signs 4 0x3120326421434362) = box11133_9_gram34_run0 :=
  box11133_9_gram34_run0_eq

def box11133_9_gram34 : Tree 12 := .close 4 0x3120326421434362
private theorem box11133_9_gram34_checked : box11133_9_gram34.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram34_run (by decide +kernel)

def box11133_9_gram30 : Tree 12 := .split 4 0x9243324093644031 3 6 (91004622774181) box11133_9_gram31 box11133_9_gram34
private theorem box11133_9_gram30_checked : box11133_9_gram30.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram16_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram30_run box11133_9_gram30_left_eq box11133_9_gram30_right_eq box11133_9_gram31_checked box11133_9_gram34_checked

def box11133_9_gram16 : Tree 12 := .split 0 0x0 3 4 (63244974698219) box11133_9_gram17 box11133_9_gram30
private theorem box11133_9_gram16_checked : box11133_9_gram16.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram16_run box11133_9_gram16_left_eq box11133_9_gram16_right_eq box11133_9_gram17_checked box11133_9_gram30_checked

def box11133_9_gram2 : Tree 12 := .split 2 0x32102140 3 6 (68442217470092) box11133_9_gram3 box11133_9_gram16
private theorem box11133_9_gram2_checked : box11133_9_gram2.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram2_run box11133_9_gram2_left_eq box11133_9_gram2_right_eq box11133_9_gram3_checked box11133_9_gram16_checked

private def box11133_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram1_right.bind (run row11133Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11133_9_gram35_run0 : Option (Grid 12) := box11133_9_gram35_run0Rows.map Grid.ofRows
private theorem box11133_9_gram35_run0_eq : (box11133_9_gram1_right.bind (run row11133Orientation.signs 1 0x3041)) = box11133_9_gram35_run0 := by decide +kernel

private theorem box11133_9_gram35_run : box11133_9_gram1_right.bind (run row11133Orientation.signs 1 0x3041) = box11133_9_gram35_run0 :=
  box11133_9_gram35_run0_eq

def box11133_9_gram35 : Tree 12 := .close 1 0x3041
private theorem box11133_9_gram35_checked : box11133_9_gram35.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram35_run (by decide +kernel)

def box11133_9_gram1 : Tree 12 := .split 0 0x0 3 4 (103172542534525) box11133_9_gram2 box11133_9_gram35
private theorem box11133_9_gram1_checked : box11133_9_gram1.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram1_run box11133_9_gram1_left_eq box11133_9_gram1_right_eq box11133_9_gram2_checked box11133_9_gram35_checked

private def box11133_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361))).map Grid.toRows)
private def box11133_9_gram36_run0 : Option (Grid 12) := box11133_9_gram36_run0Rows.map Grid.ofRows
private theorem box11133_9_gram36_run0_eq : (box11133_9_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361)) = box11133_9_gram36_run0 := by decide +kernel

private theorem box11133_9_gram36_run : box11133_9_gram0_right.bind (run row11133Orientation.signs 2 0xa6434361) = box11133_9_gram36_run0 :=
  box11133_9_gram36_run0_eq

private def box11133_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram36_run0 0 0 3 4 (75233259064505) false).map Grid.toRows)
private def box11133_9_gram36_left : Option (Grid 12) := box11133_9_gram36_leftRows.map Grid.ofRows
private theorem box11133_9_gram36_left_eq : splitChild? row11133Orientation.signs box11133_9_gram36_run0 0 0 3 4 (75233259064505) false = box11133_9_gram36_left := by decide +kernel

private def box11133_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram36_run0 0 0 3 4 (75233259064505) true).map Grid.toRows)
private def box11133_9_gram36_right : Option (Grid 12) := box11133_9_gram36_rightRows.map Grid.ofRows
private theorem box11133_9_gram36_right_eq : splitChild? row11133Orientation.signs box11133_9_gram36_run0 0 0 3 4 (75233259064505) true = box11133_9_gram36_right := by decide +kernel

private def box11133_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram36_left.bind (run row11133Orientation.signs 5 0x32102130321021303264))).map Grid.toRows)
private def box11133_9_gram37_run0 : Option (Grid 12) := box11133_9_gram37_run0Rows.map Grid.ofRows
private theorem box11133_9_gram37_run0_eq : (box11133_9_gram36_left.bind (run row11133Orientation.signs 5 0x32102130321021303264)) = box11133_9_gram37_run0 := by decide +kernel

private theorem box11133_9_gram37_run : box11133_9_gram36_left.bind (run row11133Orientation.signs 5 0x32102130321021303264) = box11133_9_gram37_run0 :=
  box11133_9_gram37_run0_eq

private def box11133_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram37_run0 0 0 3 6 (141665200439990) false).map Grid.toRows)
private def box11133_9_gram37_left : Option (Grid 12) := box11133_9_gram37_leftRows.map Grid.ofRows
private theorem box11133_9_gram37_left_eq : splitChild? row11133Orientation.signs box11133_9_gram37_run0 0 0 3 6 (141665200439990) false = box11133_9_gram37_left := by decide +kernel

private def box11133_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram37_run0 0 0 3 6 (141665200439990) true).map Grid.toRows)
private def box11133_9_gram37_right : Option (Grid 12) := box11133_9_gram37_rightRows.map Grid.ofRows
private theorem box11133_9_gram37_right_eq : splitChild? row11133Orientation.signs box11133_9_gram37_run0 0 0 3 6 (141665200439990) true = box11133_9_gram37_right := by decide +kernel

private def box11133_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram37_left.bind (run row11133Orientation.signs 1 0xa376))).map Grid.toRows)
private def box11133_9_gram38_run0 : Option (Grid 12) := box11133_9_gram38_run0Rows.map Grid.ofRows
private theorem box11133_9_gram38_run0_eq : (box11133_9_gram37_left.bind (run row11133Orientation.signs 1 0xa376)) = box11133_9_gram38_run0 := by decide +kernel

private theorem box11133_9_gram38_run : box11133_9_gram37_left.bind (run row11133Orientation.signs 1 0xa376) = box11133_9_gram38_run0 :=
  box11133_9_gram38_run0_eq

private def box11133_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram38_run0 0 0 3 4 (49275332963209) false).map Grid.toRows)
private def box11133_9_gram38_left : Option (Grid 12) := box11133_9_gram38_leftRows.map Grid.ofRows
private theorem box11133_9_gram38_left_eq : splitChild? row11133Orientation.signs box11133_9_gram38_run0 0 0 3 4 (49275332963209) false = box11133_9_gram38_left := by decide +kernel

private def box11133_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram38_run0 0 0 3 4 (49275332963209) true).map Grid.toRows)
private def box11133_9_gram38_right : Option (Grid 12) := box11133_9_gram38_rightRows.map Grid.ofRows
private theorem box11133_9_gram38_right_eq : splitChild? row11133Orientation.signs box11133_9_gram38_run0 0 0 3 4 (49275332963209) true = box11133_9_gram38_right := by decide +kernel

private def box11133_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram38_left.bind (run row11133Orientation.signs 4 0x9083324093644031))).map Grid.toRows)
private def box11133_9_gram39_run0 : Option (Grid 12) := box11133_9_gram39_run0Rows.map Grid.ofRows
private theorem box11133_9_gram39_run0_eq : (box11133_9_gram38_left.bind (run row11133Orientation.signs 4 0x9083324093644031)) = box11133_9_gram39_run0 := by decide +kernel

private theorem box11133_9_gram39_run : box11133_9_gram38_left.bind (run row11133Orientation.signs 4 0x9083324093644031) = box11133_9_gram39_run0 :=
  box11133_9_gram39_run0_eq

private def box11133_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram39_run0 0 0 3 6 (127616114259130) false).map Grid.toRows)
private def box11133_9_gram39_left : Option (Grid 12) := box11133_9_gram39_leftRows.map Grid.ofRows
private theorem box11133_9_gram39_left_eq : splitChild? row11133Orientation.signs box11133_9_gram39_run0 0 0 3 6 (127616114259130) false = box11133_9_gram39_left := by decide +kernel

private def box11133_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram39_run0 0 0 3 6 (127616114259130) true).map Grid.toRows)
private def box11133_9_gram39_right : Option (Grid 12) := box11133_9_gram39_rightRows.map Grid.ofRows
private theorem box11133_9_gram39_right_eq : splitChild? row11133Orientation.signs box11133_9_gram39_run0 0 0 3 6 (127616114259130) true = box11133_9_gram39_right := by decide +kernel

private theorem box11133_9_gram40_run : box11133_9_gram39_left.bind (run row11133Orientation.signs 0 0x0) = box11133_9_gram39_left :=
  run_from_zero row11133Orientation.signs 0 box11133_9_gram39_left

private def box11133_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram39_left 0 0 3 4 (36296369912561) false).map Grid.toRows)
private def box11133_9_gram40_left : Option (Grid 12) := box11133_9_gram40_leftRows.map Grid.ofRows
private theorem box11133_9_gram40_left_eq : splitChild? row11133Orientation.signs box11133_9_gram39_left 0 0 3 4 (36296369912561) false = box11133_9_gram40_left := by decide +kernel

private def box11133_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_9_gram39_left 0 0 3 4 (36296369912561) true).map Grid.toRows)
private def box11133_9_gram40_right : Option (Grid 12) := box11133_9_gram40_rightRows.map Grid.ofRows
private theorem box11133_9_gram40_right_eq : splitChild? row11133Orientation.signs box11133_9_gram39_left 0 0 3 4 (36296369912561) true = box11133_9_gram40_right := by decide +kernel

private def box11133_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram40_left.bind (run row11133Orientation.signs 32 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943b243b342b398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b2a5b943b243b398a2b5b943b243b398b943b398b943b398b943b342324093644031))).map Grid.toRows)
private def box11133_9_gram41_run0 : Option (Grid 12) := box11133_9_gram41_run0Rows.map Grid.ofRows
private theorem box11133_9_gram41_run0_eq : (box11133_9_gram40_left.bind (run row11133Orientation.signs 32 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943b243b342b398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b2a5b943b243b398a2b5b943b243b398b943b398b943b398b943b342324093644031)) = box11133_9_gram41_run0 := by decide +kernel

private def box11133_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram41_run0.bind (run row11133Orientation.signs 14 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943))).map Grid.toRows)
private def box11133_9_gram41_run32 : Option (Grid 12) := box11133_9_gram41_run32Rows.map Grid.ofRows
private theorem box11133_9_gram41_run32_eq : (box11133_9_gram41_run0.bind (run row11133Orientation.signs 14 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943)) = box11133_9_gram41_run32 := by decide +kernel

private theorem box11133_9_gram41_run : box11133_9_gram40_left.bind (run row11133Orientation.signs 46 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943b243b342b398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b2a5b943b243b398a2b5b943b243b398b943b398b943b398b943b342324093644031) = box11133_9_gram41_run32 :=
  run_from_eq row11133Orientation.signs 32 14 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943b243b342b398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b2a5b943b243b398a2b5b943b243b398b943b398b943b398b943b342324093644031 box11133_9_gram41_run0_eq (box11133_9_gram41_run32_eq)

def box11133_9_gram41 : Tree 12 := .close 46 0x32a6a376a2b5b2a532b4a673a643b243a342b398a397a2b5b2a5b943b243b342b398a2b5b2a5b943b243b342b398a2b5b2a5b943b243b398a2b5b2a5b943b243b398a2b5b943b243b398b943b398b943b398b943b342324093644031
private theorem box11133_9_gram41_checked : box11133_9_gram41.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box11133_9_gram41_run (by decide +kernel)

private def box11133_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram40_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_9_gram42_run0 : Option (Grid 12) := box11133_9_gram42_run0Rows.map Grid.ofRows
private theorem box11133_9_gram42_run0_eq : (box11133_9_gram40_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_9_gram42_run0 := by decide +kernel

private theorem box11133_9_gram42_run : box11133_9_gram40_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_9_gram42_run0 :=
  box11133_9_gram42_run0_eq

def box11133_9_gram42 : Tree 12 := .close 3 0x432032644031
private theorem box11133_9_gram42_checked : box11133_9_gram42.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram42_run (by decide +kernel)

def box11133_9_gram40 : Tree 12 := .split 0 0x0 3 4 (36296369912561) box11133_9_gram41 box11133_9_gram42
private theorem box11133_9_gram40_checked : box11133_9_gram40.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram39_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram40_run box11133_9_gram40_left_eq box11133_9_gram40_right_eq box11133_9_gram41_checked box11133_9_gram42_checked

private def box11133_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram39_right.bind (run row11133Orientation.signs 32 0x60526573607350725362705265325021537651725142653253203210509772634263706365439062603221305320321050979243904395629062213053a7a397936432646083706392436031))).map Grid.toRows)
private def box11133_9_gram43_run0 : Option (Grid 12) := box11133_9_gram43_run0Rows.map Grid.ofRows
private theorem box11133_9_gram43_run0_eq : (box11133_9_gram39_right.bind (run row11133Orientation.signs 32 0x60526573607350725362705265325021537651725142653253203210509772634263706365439062603221305320321050979243904395629062213053a7a397936432646083706392436031)) = box11133_9_gram43_run0 := by decide +kernel

private def box11133_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram43_run0.bind (run row11133Orientation.signs 6 0x605265736073507253627052))).map Grid.toRows)
private def box11133_9_gram43_run32 : Option (Grid 12) := box11133_9_gram43_run32Rows.map Grid.ofRows
private theorem box11133_9_gram43_run32_eq : (box11133_9_gram43_run0.bind (run row11133Orientation.signs 6 0x605265736073507253627052)) = box11133_9_gram43_run32 := by decide +kernel

private theorem box11133_9_gram43_run : box11133_9_gram39_right.bind (run row11133Orientation.signs 38 0x60526573607350725362705265325021537651725142653253203210509772634263706365439062603221305320321050979243904395629062213053a7a397936432646083706392436031) = box11133_9_gram43_run32 :=
  run_from_eq row11133Orientation.signs 32 6 0x60526573607350725362705265325021537651725142653253203210509772634263706365439062603221305320321050979243904395629062213053a7a397936432646083706392436031 box11133_9_gram43_run0_eq (box11133_9_gram43_run32_eq)

def box11133_9_gram43 : Tree 12 := .close 38 0x60526573607350725362705265325021537651725142653253203210509772634263706365439062603221305320321050979243904395629062213053a7a397936432646083706392436031
private theorem box11133_9_gram43_checked : box11133_9_gram43.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram43_run (by decide +kernel)

def box11133_9_gram39 : Tree 12 := .split 4 0x9083324093644031 3 6 (127616114259130) box11133_9_gram40 box11133_9_gram43
private theorem box11133_9_gram39_checked : box11133_9_gram39.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram39_run box11133_9_gram39_left_eq box11133_9_gram39_right_eq box11133_9_gram40_checked box11133_9_gram43_checked

private def box11133_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram38_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_9_gram44_run0 : Option (Grid 12) := box11133_9_gram44_run0Rows.map Grid.ofRows
private theorem box11133_9_gram44_run0_eq : (box11133_9_gram38_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_9_gram44_run0 := by decide +kernel

private theorem box11133_9_gram44_run : box11133_9_gram38_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_9_gram44_run0 :=
  box11133_9_gram44_run0_eq

def box11133_9_gram44 : Tree 12 := .close 3 0x432032644031
private theorem box11133_9_gram44_checked : box11133_9_gram44.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram44_run (by decide +kernel)

def box11133_9_gram38 : Tree 12 := .split 1 0xa376 3 4 (49275332963209) box11133_9_gram39 box11133_9_gram44
private theorem box11133_9_gram38_checked : box11133_9_gram38.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram37_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram38_run box11133_9_gram38_left_eq box11133_9_gram38_right_eq box11133_9_gram39_checked box11133_9_gram44_checked

private def box11133_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram37_right.bind (run row11133Orientation.signs 32 0x21656194657351729162653271326132513221305320321053a7a39750976394a96493643264a6737263706390439062506260327261924140314321213065a7a397a37663949364326460839163a64343623261))).map Grid.toRows)
private def box11133_9_gram45_run0 : Option (Grid 12) := box11133_9_gram45_run0Rows.map Grid.ofRows
private theorem box11133_9_gram45_run0_eq : (box11133_9_gram37_right.bind (run row11133Orientation.signs 32 0x21656194657351729162653271326132513221305320321053a7a39750976394a96493643264a6737263706390439062506260327261924140314321213065a7a397a37663949364326460839163a64343623261)) = box11133_9_gram45_run0 := by decide +kernel

private def box11133_9_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram45_run0.bind (run row11133Orientation.signs 10 0x2165619465735172916265327132613251322130))).map Grid.toRows)
private def box11133_9_gram45_run32 : Option (Grid 12) := box11133_9_gram45_run32Rows.map Grid.ofRows
private theorem box11133_9_gram45_run32_eq : (box11133_9_gram45_run0.bind (run row11133Orientation.signs 10 0x2165619465735172916265327132613251322130)) = box11133_9_gram45_run32 := by decide +kernel

private theorem box11133_9_gram45_run : box11133_9_gram37_right.bind (run row11133Orientation.signs 42 0x21656194657351729162653271326132513221305320321053a7a39750976394a96493643264a6737263706390439062506260327261924140314321213065a7a397a37663949364326460839163a64343623261) = box11133_9_gram45_run32 :=
  run_from_eq row11133Orientation.signs 32 10 0x21656194657351729162653271326132513221305320321053a7a39750976394a96493643264a6737263706390439062506260327261924140314321213065a7a397a37663949364326460839163a64343623261 box11133_9_gram45_run0_eq (box11133_9_gram45_run32_eq)

def box11133_9_gram45 : Tree 12 := .close 42 0x21656194657351729162653271326132513221305320321053a7a39750976394a96493643264a6737263706390439062506260327261924140314321213065a7a397a37663949364326460839163a64343623261
private theorem box11133_9_gram45_checked : box11133_9_gram45.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram45_run (by decide +kernel)

def box11133_9_gram37 : Tree 12 := .split 5 0x32102130321021303264 3 6 (141665200439990) box11133_9_gram38 box11133_9_gram45
private theorem box11133_9_gram37_checked : box11133_9_gram37.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box11133_9_gram37_run box11133_9_gram37_left_eq box11133_9_gram37_right_eq box11133_9_gram38_checked box11133_9_gram45_checked

private def box11133_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_9_gram36_right.bind (run row11133Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11133_9_gram46_run0 : Option (Grid 12) := box11133_9_gram46_run0Rows.map Grid.ofRows
private theorem box11133_9_gram46_run0_eq : (box11133_9_gram36_right.bind (run row11133Orientation.signs 2 0x31203264)) = box11133_9_gram46_run0 := by decide +kernel

private theorem box11133_9_gram46_run : box11133_9_gram36_right.bind (run row11133Orientation.signs 2 0x31203264) = box11133_9_gram46_run0 :=
  box11133_9_gram46_run0_eq

def box11133_9_gram46 : Tree 12 := .close 2 0x31203264
private theorem box11133_9_gram46_checked : box11133_9_gram46.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box11133_9_gram46_run (by decide +kernel)

def box11133_9_gram36 : Tree 12 := .split 2 0xa6434361 3 4 (75233259064505) box11133_9_gram37 box11133_9_gram46
private theorem box11133_9_gram36_checked : box11133_9_gram36.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_9_gram36_run box11133_9_gram36_left_eq box11133_9_gram36_right_eq box11133_9_gram37_checked box11133_9_gram46_checked

def box11133_9_gram0 : Tree 12 := .split 11 0xb2a5a2b5b2a5a2b5b2a5a2b5b2a5a2b595a75142b042 3 6 (113567028078271) box11133_9_gram1 box11133_9_gram36
private theorem box11133_9_gram0_checked : box11133_9_gram0.checkToFrom row11133Orientation.signs (fun _ => false) box11133_9_start = true :=
  Tree.checkToFrom_split_eq box11133_9_gram0_run box11133_9_gram0_left_eq box11133_9_gram0_right_eq box11133_9_gram1_checked box11133_9_gram36_checked

def box11133_9 : CoherenceTree 12 := .box box11133_9_gram0

theorem box11133_9_checked : box11133_9.withAngles row11133Pattern row11133Orientation.signs row11133Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11133Pattern) (s := row11133Orientation.signs) (cuts := row11133Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box11133_9_gram0)
    box11133_9_start_eq box11133_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
