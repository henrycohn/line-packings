module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box19921_7_start : Option (Grid 12) := box19921_7_startRows.map Grid.ofRows
private theorem box19921_7_start_eq : (some (angleStart row19921Pattern row19921Cuts (206373934487043, 206743370393976))) = box19921_7_start := by decide +kernel

private def box19921_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_start.bind (run row19921Orientation.signs 18 0xb3a7a3b7b3a7a3b7b3a7b2657051502121303210a3b72153425121303210b3a821535471))).map Grid.toRows)
private def box19921_7_gram0_run0 : Option (Grid 12) := box19921_7_gram0_run0Rows.map Grid.ofRows
private theorem box19921_7_gram0_run0_eq : (box19921_7_start.bind (run row19921Orientation.signs 18 0xb3a7a3b7b3a7a3b7b3a7b2657051502121303210a3b72153425121303210b3a821535471)) = box19921_7_gram0_run0 := by decide +kernel

private theorem box19921_7_gram0_run : box19921_7_start.bind (run row19921Orientation.signs 18 0xb3a7a3b7b3a7a3b7b3a7b2657051502121303210a3b72153425121303210b3a821535471) = box19921_7_gram0_run0 :=
  box19921_7_gram0_run0_eq

private def box19921_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram0_run0 0 0 1 11 (113944985933378) false).map Grid.toRows)
private def box19921_7_gram0_left : Option (Grid 12) := box19921_7_gram0_leftRows.map Grid.ofRows
private theorem box19921_7_gram0_left_eq : splitChild? row19921Orientation.signs box19921_7_gram0_run0 0 0 1 11 (113944985933378) false = box19921_7_gram0_left := by decide +kernel

private def box19921_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram0_run0 0 0 1 11 (113944985933378) true).map Grid.toRows)
private def box19921_7_gram0_right : Option (Grid 12) := box19921_7_gram0_rightRows.map Grid.ofRows
private theorem box19921_7_gram0_right_eq : splitChild? row19921Orientation.signs box19921_7_gram0_run0 0 0 1 11 (113944985933378) true = box19921_7_gram0_right := by decide +kernel

private def box19921_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram0_left.bind (run row19921Orientation.signs 14 0x6052502121303210b25321532130321021303210215365b2b4513210))).map Grid.toRows)
private def box19921_7_gram1_run0 : Option (Grid 12) := box19921_7_gram1_run0Rows.map Grid.ofRows
private theorem box19921_7_gram1_run0_eq : (box19921_7_gram0_left.bind (run row19921Orientation.signs 14 0x6052502121303210b25321532130321021303210215365b2b4513210)) = box19921_7_gram1_run0 := by decide +kernel

private theorem box19921_7_gram1_run : box19921_7_gram0_left.bind (run row19921Orientation.signs 14 0x6052502121303210b25321532130321021303210215365b2b4513210) = box19921_7_gram1_run0 :=
  box19921_7_gram1_run0_eq

private def box19921_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram1_run0 0 0 1 11 (67545793703079) false).map Grid.toRows)
private def box19921_7_gram1_left : Option (Grid 12) := box19921_7_gram1_leftRows.map Grid.ofRows
private theorem box19921_7_gram1_left_eq : splitChild? row19921Orientation.signs box19921_7_gram1_run0 0 0 1 11 (67545793703079) false = box19921_7_gram1_left := by decide +kernel

private def box19921_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram1_run0 0 0 1 11 (67545793703079) true).map Grid.toRows)
private def box19921_7_gram1_right : Option (Grid 12) := box19921_7_gram1_rightRows.map Grid.ofRows
private theorem box19921_7_gram1_right_eq : splitChild? row19921Orientation.signs box19921_7_gram1_run0 0 0 1 11 (67545793703079) true = box19921_7_gram1_right := by decide +kernel

private def box19921_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram1_left.bind (run row19921Orientation.signs 4 0x312021b532b1b231))).map Grid.toRows)
private def box19921_7_gram2_run0 : Option (Grid 12) := box19921_7_gram2_run0Rows.map Grid.ofRows
private theorem box19921_7_gram2_run0_eq : (box19921_7_gram1_left.bind (run row19921Orientation.signs 4 0x312021b532b1b231)) = box19921_7_gram2_run0 := by decide +kernel

private theorem box19921_7_gram2_run : box19921_7_gram1_left.bind (run row19921Orientation.signs 4 0x312021b532b1b231) = box19921_7_gram2_run0 :=
  box19921_7_gram2_run0_eq

def box19921_7_gram2 : Tree 12 := .close 4 0x312021b532b1b231
private theorem box19921_7_gram2_checked : box19921_7_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_7_gram2_run (by decide +kernel)

private def box19921_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_7_gram3_run0 : Option (Grid 12) := box19921_7_gram3_run0Rows.map Grid.ofRows
private theorem box19921_7_gram3_run0_eq : (box19921_7_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_7_gram3_run0 := by decide +kernel

private theorem box19921_7_gram3_run : box19921_7_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_7_gram3_run0 :=
  box19921_7_gram3_run0_eq

private def box19921_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram3_run0 0 0 3 11 (-82942925561442) false).map Grid.toRows)
private def box19921_7_gram3_left : Option (Grid 12) := box19921_7_gram3_leftRows.map Grid.ofRows
private theorem box19921_7_gram3_left_eq : splitChild? row19921Orientation.signs box19921_7_gram3_run0 0 0 3 11 (-82942925561442) false = box19921_7_gram3_left := by decide +kernel

private def box19921_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram3_run0 0 0 3 11 (-82942925561442) true).map Grid.toRows)
private def box19921_7_gram3_right : Option (Grid 12) := box19921_7_gram3_rightRows.map Grid.ofRows
private theorem box19921_7_gram3_right_eq : splitChild? row19921Orientation.signs box19921_7_gram3_run0 0 0 3 11 (-82942925561442) true = box19921_7_gram3_right := by decide +kernel

private def box19921_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram3_left.bind (run row19921Orientation.signs 15 0xb073b3a7a1b5a5b3b253a0514231a3b7b3a7a1b543a5a5b3a3b7b3a7a3b7))).map Grid.toRows)
private def box19921_7_gram4_run0 : Option (Grid 12) := box19921_7_gram4_run0Rows.map Grid.ofRows
private theorem box19921_7_gram4_run0_eq : (box19921_7_gram3_left.bind (run row19921Orientation.signs 15 0xb073b3a7a1b5a5b3b253a0514231a3b7b3a7a1b543a5a5b3a3b7b3a7a3b7)) = box19921_7_gram4_run0 := by decide +kernel

private theorem box19921_7_gram4_run : box19921_7_gram3_left.bind (run row19921Orientation.signs 15 0xb073b3a7a1b5a5b3b253a0514231a3b7b3a7a1b543a5a5b3a3b7b3a7a3b7) = box19921_7_gram4_run0 :=
  box19921_7_gram4_run0_eq

private def box19921_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram4_run0 0 0 1 11 (90745389818228) false).map Grid.toRows)
private def box19921_7_gram4_left : Option (Grid 12) := box19921_7_gram4_leftRows.map Grid.ofRows
private theorem box19921_7_gram4_left_eq : splitChild? row19921Orientation.signs box19921_7_gram4_run0 0 0 1 11 (90745389818228) false = box19921_7_gram4_left := by decide +kernel

private def box19921_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram4_run0 0 0 1 11 (90745389818228) true).map Grid.toRows)
private def box19921_7_gram4_right : Option (Grid 12) := box19921_7_gram4_rightRows.map Grid.ofRows
private theorem box19921_7_gram4_right_eq : splitChild? row19921Orientation.signs box19921_7_gram4_run0 0 0 1 11 (90745389818228) true = box19921_7_gram4_right := by decide +kernel

private def box19921_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram4_left.bind (run row19921Orientation.signs 3 0x10b3b051b031))).map Grid.toRows)
private def box19921_7_gram5_run0 : Option (Grid 12) := box19921_7_gram5_run0Rows.map Grid.ofRows
private theorem box19921_7_gram5_run0_eq : (box19921_7_gram4_left.bind (run row19921Orientation.signs 3 0x10b3b051b031)) = box19921_7_gram5_run0 := by decide +kernel

private theorem box19921_7_gram5_run : box19921_7_gram4_left.bind (run row19921Orientation.signs 3 0x10b3b051b031) = box19921_7_gram5_run0 :=
  box19921_7_gram5_run0_eq

def box19921_7_gram5 : Tree 12 := .close 3 0x10b3b051b031
private theorem box19921_7_gram5_checked : box19921_7_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram4_left = true :=
  Tree.checkToFrom_close_eq box19921_7_gram5_run (by decide +kernel)

private def box19921_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram4_right.bind (run row19921Orientation.signs 21 0x61a464b061b060b260b12130321021b561a4b073b25364b063a03210a1b721b5a0b370b360b26152b051))).map Grid.toRows)
private def box19921_7_gram6_run0 : Option (Grid 12) := box19921_7_gram6_run0Rows.map Grid.ofRows
private theorem box19921_7_gram6_run0_eq : (box19921_7_gram4_right.bind (run row19921Orientation.signs 21 0x61a464b061b060b260b12130321021b561a4b073b25364b063a03210a1b721b5a0b370b360b26152b051)) = box19921_7_gram6_run0 := by decide +kernel

private theorem box19921_7_gram6_run : box19921_7_gram4_right.bind (run row19921Orientation.signs 21 0x61a464b061b060b260b12130321021b561a4b073b25364b063a03210a1b721b5a0b370b360b26152b051) = box19921_7_gram6_run0 :=
  box19921_7_gram6_run0_eq

private def box19921_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram6_run0 0 0 1 11 (102345187875803) false).map Grid.toRows)
private def box19921_7_gram6_left : Option (Grid 12) := box19921_7_gram6_leftRows.map Grid.ofRows
private theorem box19921_7_gram6_left_eq : splitChild? row19921Orientation.signs box19921_7_gram6_run0 0 0 1 11 (102345187875803) false = box19921_7_gram6_left := by decide +kernel

private def box19921_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram6_run0 0 0 1 11 (102345187875803) true).map Grid.toRows)
private def box19921_7_gram6_right : Option (Grid 12) := box19921_7_gram6_rightRows.map Grid.ofRows
private theorem box19921_7_gram6_right_eq : splitChild? row19921Orientation.signs box19921_7_gram6_run0 0 0 1 11 (102345187875803) true = box19921_7_gram6_right := by decide +kernel

private def box19921_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram6_left.bind (run row19921Orientation.signs 26 0x724172402130321021b642a661a472b3a263b253a25363b264b1b4a1b251724021303210a1b763a7a1b521b570b361b276b1b051))).map Grid.toRows)
private def box19921_7_gram7_run0 : Option (Grid 12) := box19921_7_gram7_run0Rows.map Grid.ofRows
private theorem box19921_7_gram7_run0_eq : (box19921_7_gram6_left.bind (run row19921Orientation.signs 26 0x724172402130321021b642a661a472b3a263b253a25363b264b1b4a1b251724021303210a1b763a7a1b521b570b361b276b1b051)) = box19921_7_gram7_run0 := by decide +kernel

private theorem box19921_7_gram7_run : box19921_7_gram6_left.bind (run row19921Orientation.signs 26 0x724172402130321021b642a661a472b3a263b253a25363b264b1b4a1b251724021303210a1b763a7a1b521b570b361b276b1b051) = box19921_7_gram7_run0 :=
  box19921_7_gram7_run0_eq

def box19921_7_gram7 : Tree 12 := .close 26 0x724172402130321021b642a661a472b3a263b253a25363b264b1b4a1b251724021303210a1b763a7a1b521b570b361b276b1b051
private theorem box19921_7_gram7_checked : box19921_7_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box19921_7_gram7_run (by decide +kernel)

private def box19921_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram6_right.bind (run row19921Orientation.signs 6 0x632060b161a464b1a1b761b2))).map Grid.toRows)
private def box19921_7_gram8_run0 : Option (Grid 12) := box19921_7_gram8_run0Rows.map Grid.ofRows
private theorem box19921_7_gram8_run0_eq : (box19921_7_gram6_right.bind (run row19921Orientation.signs 6 0x632060b161a464b1a1b761b2)) = box19921_7_gram8_run0 := by decide +kernel

private theorem box19921_7_gram8_run : box19921_7_gram6_right.bind (run row19921Orientation.signs 6 0x632060b161a464b1a1b761b2) = box19921_7_gram8_run0 :=
  box19921_7_gram8_run0_eq

private def box19921_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram8_run0 0 0 3 11 (-92491615523064) false).map Grid.toRows)
private def box19921_7_gram8_left : Option (Grid 12) := box19921_7_gram8_leftRows.map Grid.ofRows
private theorem box19921_7_gram8_left_eq : splitChild? row19921Orientation.signs box19921_7_gram8_run0 0 0 3 11 (-92491615523064) false = box19921_7_gram8_left := by decide +kernel

private def box19921_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram8_run0 0 0 3 11 (-92491615523064) true).map Grid.toRows)
private def box19921_7_gram8_right : Option (Grid 12) := box19921_7_gram8_rightRows.map Grid.ofRows
private theorem box19921_7_gram8_right_eq : splitChild? row19921Orientation.signs box19921_7_gram8_run0 0 0 3 11 (-92491615523064) true = box19921_7_gram8_right := by decide +kernel

private def box19921_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram8_left.bind (run row19921Orientation.signs 29 0xb372b27172414231742172402130321042a643a5217472b3a263b253a25363b2724063203210a3b7b3a742a672b3a25360b1a3b7a5b370b3b073))).map Grid.toRows)
private def box19921_7_gram9_run0 : Option (Grid 12) := box19921_7_gram9_run0Rows.map Grid.ofRows
private theorem box19921_7_gram9_run0_eq : (box19921_7_gram8_left.bind (run row19921Orientation.signs 29 0xb372b27172414231742172402130321042a643a5217472b3a263b253a25363b2724063203210a3b7b3a742a672b3a25360b1a3b7a5b370b3b073)) = box19921_7_gram9_run0 := by decide +kernel

private theorem box19921_7_gram9_run : box19921_7_gram8_left.bind (run row19921Orientation.signs 29 0xb372b27172414231742172402130321042a643a5217472b3a263b253a25363b2724063203210a3b7b3a742a672b3a25360b1a3b7a5b370b3b073) = box19921_7_gram9_run0 :=
  box19921_7_gram9_run0_eq

def box19921_7_gram9 : Tree 12 := .close 29 0xb372b27172414231742172402130321042a643a5217472b3a263b253a25363b2724063203210a3b7b3a742a672b3a25360b1a3b7a5b370b3b073
private theorem box19921_7_gram9_checked : box19921_7_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram8_left = true :=
  Tree.checkToFrom_close_eq box19921_7_gram9_run (by decide +kernel)

private def box19921_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram8_right.bind (run row19921Orientation.signs 22 0x724172402130321021b642a661a472b3a263b253a25364b1b4a1b261724021303210a3b721b6a1b5a5b3b253))).map Grid.toRows)
private def box19921_7_gram10_run0 : Option (Grid 12) := box19921_7_gram10_run0Rows.map Grid.ofRows
private theorem box19921_7_gram10_run0_eq : (box19921_7_gram8_right.bind (run row19921Orientation.signs 22 0x724172402130321021b642a661a472b3a263b253a25364b1b4a1b261724021303210a3b721b6a1b5a5b3b253)) = box19921_7_gram10_run0 := by decide +kernel

private theorem box19921_7_gram10_run : box19921_7_gram8_right.bind (run row19921Orientation.signs 22 0x724172402130321021b642a661a472b3a263b253a25364b1b4a1b261724021303210a3b721b6a1b5a5b3b253) = box19921_7_gram10_run0 :=
  box19921_7_gram10_run0_eq

def box19921_7_gram10 : Tree 12 := .close 22 0x724172402130321021b642a661a472b3a263b253a25364b1b4a1b261724021303210a3b721b6a1b5a5b3b253
private theorem box19921_7_gram10_checked : box19921_7_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram8_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram10_run (by decide +kernel)

def box19921_7_gram8 : Tree 12 := .split 6 0x632060b161a464b1a1b761b2 3 11 (-92491615523064) box19921_7_gram9 box19921_7_gram10
private theorem box19921_7_gram8_checked : box19921_7_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box19921_7_gram8_run box19921_7_gram8_left_eq box19921_7_gram8_right_eq box19921_7_gram9_checked box19921_7_gram10_checked

def box19921_7_gram6 : Tree 12 := .split 21 0x61a464b061b060b260b12130321021b561a4b073b25364b063a03210a1b721b5a0b370b360b26152b051 1 11 (102345187875803) box19921_7_gram7 box19921_7_gram8
private theorem box19921_7_gram6_checked : box19921_7_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_7_gram6_run box19921_7_gram6_left_eq box19921_7_gram6_right_eq box19921_7_gram7_checked box19921_7_gram8_checked

def box19921_7_gram4 : Tree 12 := .split 15 0xb073b3a7a1b5a5b3b253a0514231a3b7b3a7a1b543a5a5b3a3b7b3a7a3b7 1 11 (90745389818228) box19921_7_gram5 box19921_7_gram6
private theorem box19921_7_gram4_checked : box19921_7_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram4_run box19921_7_gram4_left_eq box19921_7_gram4_right_eq box19921_7_gram5_checked box19921_7_gram6_checked

private def box19921_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram3_right.bind (run row19921Orientation.signs 20 0xb162b261b2312130321061a421b361b26152b13264b021303210b3a8a1b521b5a8b3a5b3b083b253))).map Grid.toRows)
private def box19921_7_gram11_run0 : Option (Grid 12) := box19921_7_gram11_run0Rows.map Grid.ofRows
private theorem box19921_7_gram11_run0_eq : (box19921_7_gram3_right.bind (run row19921Orientation.signs 20 0xb162b261b2312130321061a421b361b26152b13264b021303210b3a8a1b521b5a8b3a5b3b083b253)) = box19921_7_gram11_run0 := by decide +kernel

private theorem box19921_7_gram11_run : box19921_7_gram3_right.bind (run row19921Orientation.signs 20 0xb162b261b2312130321061a421b361b26152b13264b021303210b3a8a1b521b5a8b3a5b3b083b253) = box19921_7_gram11_run0 :=
  box19921_7_gram11_run0_eq

def box19921_7_gram11 : Tree 12 := .close 20 0xb162b261b2312130321061a421b361b26152b13264b021303210b3a8a1b521b5a8b3a5b3b083b253
private theorem box19921_7_gram11_checked : box19921_7_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram11_run (by decide +kernel)

def box19921_7_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-82942925561442) box19921_7_gram4 box19921_7_gram11
private theorem box19921_7_gram3_checked : box19921_7_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_7_gram3_run box19921_7_gram3_left_eq box19921_7_gram3_right_eq box19921_7_gram4_checked box19921_7_gram11_checked

def box19921_7_gram1 : Tree 12 := .split 14 0x6052502121303210b25321532130321021303210215365b2b4513210 1 11 (67545793703079) box19921_7_gram2 box19921_7_gram3
private theorem box19921_7_gram1_checked : box19921_7_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram1_run box19921_7_gram1_left_eq box19921_7_gram1_right_eq box19921_7_gram2_checked box19921_7_gram3_checked

private def box19921_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram0_right.bind (run row19921Orientation.signs 11 0x60525021213032102153213032102153213032102153))).map Grid.toRows)
private def box19921_7_gram12_run0 : Option (Grid 12) := box19921_7_gram12_run0Rows.map Grid.ofRows
private theorem box19921_7_gram12_run0_eq : (box19921_7_gram0_right.bind (run row19921Orientation.signs 11 0x60525021213032102153213032102153213032102153)) = box19921_7_gram12_run0 := by decide +kernel

private theorem box19921_7_gram12_run : box19921_7_gram0_right.bind (run row19921Orientation.signs 11 0x60525021213032102153213032102153213032102153) = box19921_7_gram12_run0 :=
  box19921_7_gram12_run0_eq

private def box19921_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram12_run0 0 0 1 11 (160344178163677) false).map Grid.toRows)
private def box19921_7_gram12_left : Option (Grid 12) := box19921_7_gram12_leftRows.map Grid.ofRows
private theorem box19921_7_gram12_left_eq : splitChild? row19921Orientation.signs box19921_7_gram12_run0 0 0 1 11 (160344178163677) false = box19921_7_gram12_left := by decide +kernel

private def box19921_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram12_run0 0 0 1 11 (160344178163677) true).map Grid.toRows)
private def box19921_7_gram12_right : Option (Grid 12) := box19921_7_gram12_rightRows.map Grid.ofRows
private theorem box19921_7_gram12_right_eq : splitChild? row19921Orientation.signs box19921_7_gram12_run0 0 0 1 11 (160344178163677) true = box19921_7_gram12_right := by decide +kernel

private theorem box19921_7_gram13_run : box19921_7_gram12_left.bind (run row19921Orientation.signs 0 0x0) = box19921_7_gram12_left :=
  run_from_zero row19921Orientation.signs 0 box19921_7_gram12_left

private def box19921_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram12_left 0 0 3 11 (-82942925561442) false).map Grid.toRows)
private def box19921_7_gram13_left : Option (Grid 12) := box19921_7_gram13_leftRows.map Grid.ofRows
private theorem box19921_7_gram13_left_eq : splitChild? row19921Orientation.signs box19921_7_gram12_left 0 0 3 11 (-82942925561442) false = box19921_7_gram13_left := by decide +kernel

private def box19921_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram12_left 0 0 3 11 (-82942925561442) true).map Grid.toRows)
private def box19921_7_gram13_right : Option (Grid 12) := box19921_7_gram13_rightRows.map Grid.ofRows
private theorem box19921_7_gram13_right_eq : splitChild? row19921Orientation.signs box19921_7_gram12_left 0 0 3 11 (-82942925561442) true = box19921_7_gram13_right := by decide +kernel

private def box19921_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram13_left.bind (run row19921Orientation.signs 18 0x87b385a3b0738073b253b3a7a8b387b3a5b3a0737081a3b7b3a787b381b3a3b7b3a7a3b7))).map Grid.toRows)
private def box19921_7_gram14_run0 : Option (Grid 12) := box19921_7_gram14_run0Rows.map Grid.ofRows
private theorem box19921_7_gram14_run0_eq : (box19921_7_gram13_left.bind (run row19921Orientation.signs 18 0x87b385a3b0738073b253b3a7a8b387b3a5b3a0737081a3b7b3a787b381b3a3b7b3a7a3b7)) = box19921_7_gram14_run0 := by decide +kernel

private theorem box19921_7_gram14_run : box19921_7_gram13_left.bind (run row19921Orientation.signs 18 0x87b385a3b0738073b253b3a7a8b387b3a5b3a0737081a3b7b3a787b381b3a3b7b3a7a3b7) = box19921_7_gram14_run0 :=
  box19921_7_gram14_run0_eq

private def box19921_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram14_run0 0 0 1 11 (137144582048527) false).map Grid.toRows)
private def box19921_7_gram14_left : Option (Grid 12) := box19921_7_gram14_leftRows.map Grid.ofRows
private theorem box19921_7_gram14_left_eq : splitChild? row19921Orientation.signs box19921_7_gram14_run0 0 0 1 11 (137144582048527) false = box19921_7_gram14_left := by decide +kernel

private def box19921_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram14_run0 0 0 1 11 (137144582048527) true).map Grid.toRows)
private def box19921_7_gram14_right : Option (Grid 12) := box19921_7_gram14_rightRows.map Grid.ofRows
private theorem box19921_7_gram14_right_eq : splitChild? row19921Orientation.signs box19921_7_gram14_run0 0 0 1 11 (137144582048527) true = box19921_7_gram14_right := by decide +kernel

private def box19921_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram14_left.bind (run row19921Orientation.signs 4 0x63a0a0b360b2b051))).map Grid.toRows)
private def box19921_7_gram15_run0 : Option (Grid 12) := box19921_7_gram15_run0Rows.map Grid.ofRows
private theorem box19921_7_gram15_run0_eq : (box19921_7_gram14_left.bind (run row19921Orientation.signs 4 0x63a0a0b360b2b051)) = box19921_7_gram15_run0 := by decide +kernel

private theorem box19921_7_gram15_run : box19921_7_gram14_left.bind (run row19921Orientation.signs 4 0x63a0a0b360b2b051) = box19921_7_gram15_run0 :=
  box19921_7_gram15_run0_eq

private def box19921_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram15_run0 0 0 1 11 (125544783990952) false).map Grid.toRows)
private def box19921_7_gram15_left : Option (Grid 12) := box19921_7_gram15_leftRows.map Grid.ofRows
private theorem box19921_7_gram15_left_eq : splitChild? row19921Orientation.signs box19921_7_gram15_run0 0 0 1 11 (125544783990952) false = box19921_7_gram15_left := by decide +kernel

private def box19921_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram15_run0 0 0 1 11 (125544783990952) true).map Grid.toRows)
private def box19921_7_gram15_right : Option (Grid 12) := box19921_7_gram15_rightRows.map Grid.ofRows
private theorem box19921_7_gram15_right_eq : splitChild? row19921Orientation.signs box19921_7_gram15_run0 0 0 1 11 (125544783990952) true = box19921_7_gram15_right := by decide +kernel

private def box19921_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram15_left.bind (run row19921Orientation.signs 3 0x847181b5b051))).map Grid.toRows)
private def box19921_7_gram16_run0 : Option (Grid 12) := box19921_7_gram16_run0Rows.map Grid.ofRows
private theorem box19921_7_gram16_run0_eq : (box19921_7_gram15_left.bind (run row19921Orientation.signs 3 0x847181b5b051)) = box19921_7_gram16_run0 := by decide +kernel

private theorem box19921_7_gram16_run : box19921_7_gram15_left.bind (run row19921Orientation.signs 3 0x847181b5b051) = box19921_7_gram16_run0 :=
  box19921_7_gram16_run0_eq

private def box19921_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram16_run0 0 0 3 11 (-92491615523064) false).map Grid.toRows)
private def box19921_7_gram16_left : Option (Grid 12) := box19921_7_gram16_leftRows.map Grid.ofRows
private theorem box19921_7_gram16_left_eq : splitChild? row19921Orientation.signs box19921_7_gram16_run0 0 0 3 11 (-92491615523064) false = box19921_7_gram16_left := by decide +kernel

private def box19921_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram16_run0 0 0 3 11 (-92491615523064) true).map Grid.toRows)
private def box19921_7_gram16_right : Option (Grid 12) := box19921_7_gram16_rightRows.map Grid.ofRows
private theorem box19921_7_gram16_right_eq : splitChild? row19921Orientation.signs box19921_7_gram16_run0 0 0 3 11 (-92491615523064) true = box19921_7_gram16_right := by decide +kernel

private def box19921_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram16_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_7_gram17_run0 : Option (Grid 12) := box19921_7_gram17_run0Rows.map Grid.ofRows
private theorem box19921_7_gram17_run0_eq : (box19921_7_gram16_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_7_gram17_run0 := by decide +kernel

private theorem box19921_7_gram17_run : box19921_7_gram16_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_7_gram17_run0 :=
  box19921_7_gram17_run0_eq

def box19921_7_gram17 : Tree 12 := .close 1 0xb031
private theorem box19921_7_gram17_checked : box19921_7_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box19921_7_gram17_run (by decide +kernel)

private def box19921_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram16_right.bind (run row19921Orientation.signs 32 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b26164b061b0b48072402130321021b661a4a1b361b38073b25363b260b250b18471423164b0b48021303210a3b7a1b581b521b543a587b3a5b385b370b3b073b253))).map Grid.toRows)
private def box19921_7_gram18_run0 : Option (Grid 12) := box19921_7_gram18_run0Rows.map Grid.ofRows
private theorem box19921_7_gram18_run0_eq : (box19921_7_gram16_right.bind (run row19921Orientation.signs 32 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b26164b061b0b48072402130321021b661a4a1b361b38073b25363b260b250b18471423164b0b48021303210a3b7a1b581b521b543a587b3a5b385b370b3b073b253)) = box19921_7_gram18_run0 := by decide +kernel

private def box19921_7_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram18_run0.bind (run row19921Orientation.signs 25 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b261))).map Grid.toRows)
private def box19921_7_gram18_run32 : Option (Grid 12) := box19921_7_gram18_run32Rows.map Grid.ofRows
private theorem box19921_7_gram18_run32_eq : (box19921_7_gram18_run0.bind (run row19921Orientation.signs 25 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b261)) = box19921_7_gram18_run32 := by decide +kernel

private theorem box19921_7_gram18_run : box19921_7_gram16_right.bind (run row19921Orientation.signs 57 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b26164b061b0b48072402130321021b661a4a1b361b38073b25363b260b250b18471423164b0b48021303210a3b7a1b581b521b543a587b3a5b385b370b3b073b253) = box19921_7_gram18_run32 :=
  run_from_eq row19921Orientation.signs 32 25 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b26164b061b0b48072402130321021b661a4a1b361b38073b25363b260b250b18471423164b0b48021303210a3b7a1b581b521b543a587b3a5b385b370b3b073b253 box19921_7_gram18_run0_eq (box19921_7_gram18_run32_eq)

def box19921_7_gram18 : Tree 12 := .close 57 0x4062604264b16081427172414031b4217421432172402130b420321086b921b642a661a4a2b372b3b253a253605265b1b26164b061b0b48072402130321021b661a4a1b361b38073b25363b260b250b18471423164b0b48021303210a3b7a1b581b521b543a587b3a5b385b370b3b073b253
private theorem box19921_7_gram18_checked : box19921_7_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram18_run (by decide +kernel)

def box19921_7_gram16 : Tree 12 := .split 3 0x847181b5b051 3 11 (-92491615523064) box19921_7_gram17 box19921_7_gram18
private theorem box19921_7_gram16_checked : box19921_7_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram16_run box19921_7_gram16_left_eq box19921_7_gram16_right_eq box19921_7_gram17_checked box19921_7_gram18_checked

private def box19921_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram15_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_7_gram19_run0 : Option (Grid 12) := box19921_7_gram19_run0Rows.map Grid.ofRows
private theorem box19921_7_gram19_run0_eq : (box19921_7_gram15_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_7_gram19_run0 := by decide +kernel

private theorem box19921_7_gram19_run : box19921_7_gram15_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_7_gram19_run0 :=
  box19921_7_gram19_run0_eq

def box19921_7_gram19 : Tree 12 := .close 1 0xb031
private theorem box19921_7_gram19_checked : box19921_7_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram19_run (by decide +kernel)

def box19921_7_gram15 : Tree 12 := .split 4 0x63a0a0b360b2b051 1 11 (125544783990952) box19921_7_gram16 box19921_7_gram19
private theorem box19921_7_gram15_checked : box19921_7_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram15_run box19921_7_gram15_left_eq box19921_7_gram15_right_eq box19921_7_gram16_checked box19921_7_gram19_checked

private def box19921_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram14_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_7_gram20_run0 : Option (Grid 12) := box19921_7_gram20_run0Rows.map Grid.ofRows
private theorem box19921_7_gram20_run0_eq : (box19921_7_gram14_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_7_gram20_run0 := by decide +kernel

private theorem box19921_7_gram20_run : box19921_7_gram14_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_7_gram20_run0 :=
  box19921_7_gram20_run0_eq

def box19921_7_gram20 : Tree 12 := .close 1 0xb031
private theorem box19921_7_gram20_checked : box19921_7_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram20_run (by decide +kernel)

def box19921_7_gram14 : Tree 12 := .split 18 0x87b385a3b0738073b253b3a7a8b387b3a5b3a0737081a3b7b3a787b381b3a3b7b3a7a3b7 1 11 (137144582048527) box19921_7_gram15 box19921_7_gram20
private theorem box19921_7_gram14_checked : box19921_7_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram14_run box19921_7_gram14_left_eq box19921_7_gram14_right_eq box19921_7_gram15_checked box19921_7_gram20_checked

private def box19921_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram13_right.bind (run row19921Orientation.signs 18 0x81b585a3a153a3b786b9b9a8b3a8a8b787b3a5b3b25363b263b8b3a8a8b772b587b3b253))).map Grid.toRows)
private def box19921_7_gram21_run0 : Option (Grid 12) := box19921_7_gram21_run0Rows.map Grid.ofRows
private theorem box19921_7_gram21_run0_eq : (box19921_7_gram13_right.bind (run row19921Orientation.signs 18 0x81b585a3a153a3b786b9b9a8b3a8a8b787b3a5b3b25363b263b8b3a8a8b772b587b3b253)) = box19921_7_gram21_run0 := by decide +kernel

private theorem box19921_7_gram21_run : box19921_7_gram13_right.bind (run row19921Orientation.signs 18 0x81b585a3a153a3b786b9b9a8b3a8a8b787b3a5b3b25363b263b8b3a8a8b772b587b3b253) = box19921_7_gram21_run0 :=
  box19921_7_gram21_run0_eq

private def box19921_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram21_run0 0 0 1 11 (137144582048527) false).map Grid.toRows)
private def box19921_7_gram21_left : Option (Grid 12) := box19921_7_gram21_leftRows.map Grid.ofRows
private theorem box19921_7_gram21_left_eq : splitChild? row19921Orientation.signs box19921_7_gram21_run0 0 0 1 11 (137144582048527) false = box19921_7_gram21_left := by decide +kernel

private def box19921_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram21_run0 0 0 1 11 (137144582048527) true).map Grid.toRows)
private def box19921_7_gram21_right : Option (Grid 12) := box19921_7_gram21_rightRows.map Grid.ofRows
private theorem box19921_7_gram21_right_eq : splitChild? row19921Orientation.signs box19921_7_gram21_run0 0 0 1 11 (137144582048527) true = box19921_7_gram21_right := by decide +kernel

private def box19921_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram21_left.bind (run row19921Orientation.signs 24 0x603263b22130321021b576a3b2532130321021b5b253725365b22130321021b5b253213032102130321070b821b5b051))).map Grid.toRows)
private def box19921_7_gram22_run0 : Option (Grid 12) := box19921_7_gram22_run0Rows.map Grid.ofRows
private theorem box19921_7_gram22_run0_eq : (box19921_7_gram21_left.bind (run row19921Orientation.signs 24 0x603263b22130321021b576a3b2532130321021b5b253725365b22130321021b5b253213032102130321070b821b5b051)) = box19921_7_gram22_run0 := by decide +kernel

private theorem box19921_7_gram22_run : box19921_7_gram21_left.bind (run row19921Orientation.signs 24 0x603263b22130321021b576a3b2532130321021b5b253725365b22130321021b5b253213032102130321070b821b5b051) = box19921_7_gram22_run0 :=
  box19921_7_gram22_run0_eq

private def box19921_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram22_run0 0 0 3 11 (-68336737756883) false).map Grid.toRows)
private def box19921_7_gram22_left : Option (Grid 12) := box19921_7_gram22_leftRows.map Grid.ofRows
private theorem box19921_7_gram22_left_eq : splitChild? row19921Orientation.signs box19921_7_gram22_run0 0 0 3 11 (-68336737756883) false = box19921_7_gram22_left := by decide +kernel

private def box19921_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_7_gram22_run0 0 0 3 11 (-68336737756883) true).map Grid.toRows)
private def box19921_7_gram22_right : Option (Grid 12) := box19921_7_gram22_rightRows.map Grid.ofRows
private theorem box19921_7_gram22_right_eq : splitChild? row19921Orientation.signs box19921_7_gram22_run0 0 0 3 11 (-68336737756883) true = box19921_7_gram22_right := by decide +kernel

private def box19921_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram22_left.bind (run row19921Orientation.signs 32 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a842a681b521b543a561a4a8b3a5b3a2b376a385a3a173b253a25363b261b260b261726152423164b021303210a3b7a1b521b543a5a8b3a5b372b370b3b073b253))).map Grid.toRows)
private def box19921_7_gram23_run0 : Option (Grid 12) := box19921_7_gram23_run0Rows.map Grid.ofRows
private theorem box19921_7_gram23_run0_eq : (box19921_7_gram22_left.bind (run row19921Orientation.signs 32 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a842a681b521b543a561a4a8b3a5b3a2b376a385a3a173b253a25363b261b260b261726152423164b021303210a3b7a1b521b543a5a8b3a5b372b370b3b073b253)) = box19921_7_gram23_run0 := by decide +kernel

private def box19921_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram23_run0.bind (run row19921Orientation.signs 32 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a8))).map Grid.toRows)
private def box19921_7_gram23_run32 : Option (Grid 12) := box19921_7_gram23_run32Rows.map Grid.ofRows
private theorem box19921_7_gram23_run32_eq : (box19921_7_gram23_run0.bind (run row19921Orientation.signs 32 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a8)) = box19921_7_gram23_run32 := by decide +kernel

private def box19921_7_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram23_run32.bind (run row19921Orientation.signs 32 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b3))).map Grid.toRows)
private def box19921_7_gram23_run64 : Option (Grid 12) := box19921_7_gram23_run64Rows.map Grid.ofRows
private theorem box19921_7_gram23_run64_eq : (box19921_7_gram23_run32.bind (run row19921Orientation.signs 32 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b3)) = box19921_7_gram23_run64 := by decide +kernel

private def box19921_7_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram23_run64.bind (run row19921Orientation.signs 19 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b4203210))).map Grid.toRows)
private def box19921_7_gram23_run96 : Option (Grid 12) := box19921_7_gram23_run96Rows.map Grid.ofRows
private theorem box19921_7_gram23_run96_eq : (box19921_7_gram23_run64.bind (run row19921Orientation.signs 19 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b4203210)) = box19921_7_gram23_run96 := by decide +kernel

private theorem box19921_7_gram23_run : box19921_7_gram22_left.bind (run row19921Orientation.signs 115 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a842a681b521b543a561a4a8b3a5b3a2b376a385a3a173b253a25363b261b260b261726152423164b021303210a3b7a1b521b543a5a8b3a5b372b370b3b073b253) = box19921_7_gram23_run96 :=
  run_from_eq row19921Orientation.signs 32 83 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a842a681b521b543a561a4a8b3a5b3a2b376a385a3a173b253a25363b261b260b261726152423164b021303210a3b7a1b521b543a5a8b3a5b372b370b3b073b253 box19921_7_gram23_run0_eq (run_from_eq row19921Orientation.signs 32 51 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a8 box19921_7_gram23_run32_eq (run_from_eq row19921Orientation.signs 32 19 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b3 box19921_7_gram23_run64_eq (box19921_7_gram23_run96_eq)))

def box19921_7_gram23 : Tree 12 := .close 115 0x70627642704260427432647172414231403143212130321043ba2174b42174212130b420321042a62174a2b372b3b253a25371426471423172402130321042a661a42174a2b372b376a3b253a25363b261b26471724021306320321042a661a42174a2b372b376a3b253a25363b261b260816471724021306320321042a681b561a42174a2b372b376a385a3b253a25363b261b260816471637186b072402130321086b9b9a842a681b521b543a561a4a8b3a5b3a2b376a385a3a173b253a25363b261b260b261726152423164b021303210a3b7a1b521b543a5a8b3a5b372b370b3b073b253
private theorem box19921_7_gram23_checked : box19921_7_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box19921_7_gram23_run (by decide +kernel)

private def box19921_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram22_right.bind (run row19921Orientation.signs 28 0x86218160213086108210321021b661a482b382a381a3a1738073a25361b260b2615264b03210a3b8a1b521b5a8b387b3a5b370b3b083b253))).map Grid.toRows)
private def box19921_7_gram24_run0 : Option (Grid 12) := box19921_7_gram24_run0Rows.map Grid.ofRows
private theorem box19921_7_gram24_run0_eq : (box19921_7_gram22_right.bind (run row19921Orientation.signs 28 0x86218160213086108210321021b661a482b382a381a3a1738073a25361b260b2615264b03210a3b8a1b521b5a8b387b3a5b370b3b083b253)) = box19921_7_gram24_run0 := by decide +kernel

private theorem box19921_7_gram24_run : box19921_7_gram22_right.bind (run row19921Orientation.signs 28 0x86218160213086108210321021b661a482b382a381a3a1738073a25361b260b2615264b03210a3b8a1b521b5a8b387b3a5b370b3b083b253) = box19921_7_gram24_run0 :=
  box19921_7_gram24_run0_eq

def box19921_7_gram24 : Tree 12 := .close 28 0x86218160213086108210321021b661a482b382a381a3a1738073a25361b260b2615264b03210a3b8a1b521b5a8b387b3a5b370b3b083b253
private theorem box19921_7_gram24_checked : box19921_7_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram24_run (by decide +kernel)

def box19921_7_gram22 : Tree 12 := .split 24 0x603263b22130321021b576a3b2532130321021b5b253725365b22130321021b5b253213032102130321070b821b5b051 3 11 (-68336737756883) box19921_7_gram23 box19921_7_gram24
private theorem box19921_7_gram22_checked : box19921_7_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram21_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram22_run box19921_7_gram22_left_eq box19921_7_gram22_right_eq box19921_7_gram23_checked box19921_7_gram24_checked

private def box19921_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram21_right.bind (run row19921Orientation.signs 31 0xb65265b1b261b621612021b621b561a4b25360b26081b26164b0b4602130321021b661a461b260b2b08186b064b06180a1b881b561b360b2b081b471b051))).map Grid.toRows)
private def box19921_7_gram25_run0 : Option (Grid 12) := box19921_7_gram25_run0Rows.map Grid.ofRows
private theorem box19921_7_gram25_run0_eq : (box19921_7_gram21_right.bind (run row19921Orientation.signs 31 0xb65265b1b261b621612021b621b561a4b25360b26081b26164b0b4602130321021b661a461b260b2b08186b064b06180a1b881b561b360b2b081b471b051)) = box19921_7_gram25_run0 := by decide +kernel

private theorem box19921_7_gram25_run : box19921_7_gram21_right.bind (run row19921Orientation.signs 31 0xb65265b1b261b621612021b621b561a4b25360b26081b26164b0b4602130321021b661a461b260b2b08186b064b06180a1b881b561b360b2b081b471b051) = box19921_7_gram25_run0 :=
  box19921_7_gram25_run0_eq

def box19921_7_gram25 : Tree 12 := .close 31 0xb65265b1b261b621612021b621b561a4b25360b26081b26164b0b4602130321021b661a461b260b2b08186b064b06180a1b881b561b360b2b081b471b051
private theorem box19921_7_gram25_checked : box19921_7_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram25_run (by decide +kernel)

def box19921_7_gram21 : Tree 12 := .split 18 0x81b585a3a153a3b786b9b9a8b3a8a8b787b3a5b3b25363b263b8b3a8a8b772b587b3b253 1 11 (137144582048527) box19921_7_gram22 box19921_7_gram25
private theorem box19921_7_gram21_checked : box19921_7_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box19921_7_gram21_run box19921_7_gram21_left_eq box19921_7_gram21_right_eq box19921_7_gram22_checked box19921_7_gram25_checked

def box19921_7_gram13 : Tree 12 := .split 0 0x0 3 11 (-82942925561442) box19921_7_gram14 box19921_7_gram21
private theorem box19921_7_gram13_checked : box19921_7_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box19921_7_gram13_run box19921_7_gram13_left_eq box19921_7_gram13_right_eq box19921_7_gram14_checked box19921_7_gram21_checked

private def box19921_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_7_gram12_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_7_gram26_run0 : Option (Grid 12) := box19921_7_gram26_run0Rows.map Grid.ofRows
private theorem box19921_7_gram26_run0_eq : (box19921_7_gram12_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_7_gram26_run0 := by decide +kernel

private theorem box19921_7_gram26_run : box19921_7_gram12_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_7_gram26_run0 :=
  box19921_7_gram26_run0_eq

def box19921_7_gram26 : Tree 12 := .close 1 0xb031
private theorem box19921_7_gram26_checked : box19921_7_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box19921_7_gram26_run (by decide +kernel)

def box19921_7_gram12 : Tree 12 := .split 11 0x60525021213032102153213032102153213032102153 1 11 (160344178163677) box19921_7_gram13 box19921_7_gram26
private theorem box19921_7_gram12_checked : box19921_7_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_7_gram12_run box19921_7_gram12_left_eq box19921_7_gram12_right_eq box19921_7_gram13_checked box19921_7_gram26_checked

def box19921_7_gram0 : Tree 12 := .split 18 0xb3a7a3b7b3a7a3b7b3a7b2657051502121303210a3b72153425121303210b3a821535471 1 11 (113944985933378) box19921_7_gram1 box19921_7_gram12
private theorem box19921_7_gram0_checked : box19921_7_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_7_start = true :=
  Tree.checkToFrom_split_eq box19921_7_gram0_run box19921_7_gram0_left_eq box19921_7_gram0_right_eq box19921_7_gram1_checked box19921_7_gram12_checked

def box19921_7 : CoherenceTree 12 := .box box19921_7_gram0

theorem box19921_7_checked : box19921_7.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box19921_7_gram0)
    box19921_7_start_eq box19921_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
