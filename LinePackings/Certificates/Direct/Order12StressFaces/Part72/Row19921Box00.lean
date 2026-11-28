module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19921 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19921_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19921Pattern row19921Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box19921_0_start : Option (Grid 12) := box19921_0_startRows.map Grid.ofRows
private theorem box19921_0_start_eq : (some (angleStart row19921Pattern row19921Cuts (203787883138514, 204157319045446))) = box19921_0_start := by decide +kernel

private def box19921_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_start.bind (run row19921Orientation.signs 27 0xb3a72153a532a3b7b3a7a2b3b25321303210a3b7b3a721303210a3b7b3a7b2652153a3b7b3a74251723021303210b3a8705421535471))).map Grid.toRows)
private def box19921_0_gram0_run0 : Option (Grid 12) := box19921_0_gram0_run0Rows.map Grid.ofRows
private theorem box19921_0_gram0_run0_eq : (box19921_0_start.bind (run row19921Orientation.signs 27 0xb3a72153a532a3b7b3a7a2b3b25321303210a3b7b3a721303210a3b7b3a7b2652153a3b7b3a74251723021303210b3a8705421535471)) = box19921_0_gram0_run0 := by decide +kernel

private theorem box19921_0_gram0_run : box19921_0_start.bind (run row19921Orientation.signs 27 0xb3a72153a532a3b7b3a7a2b3b25321303210a3b7b3a721303210a3b7b3a7b2652153a3b7b3a74251723021303210b3a8705421535471) = box19921_0_gram0_run0 :=
  box19921_0_gram0_run0_eq

private def box19921_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram0_run0 0 0 1 11 (117933932067917) false).map Grid.toRows)
private def box19921_0_gram0_left : Option (Grid 12) := box19921_0_gram0_leftRows.map Grid.ofRows
private theorem box19921_0_gram0_left_eq : splitChild? row19921Orientation.signs box19921_0_gram0_run0 0 0 1 11 (117933932067917) false = box19921_0_gram0_left := by decide +kernel

private def box19921_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram0_run0 0 0 1 11 (117933932067917) true).map Grid.toRows)
private def box19921_0_gram0_right : Option (Grid 12) := box19921_0_gram0_rightRows.map Grid.ofRows
private theorem box19921_0_gram0_right_eq : splitChild? row19921Orientation.signs box19921_0_gram0_run0 0 0 1 11 (117933932067917) true = box19921_0_gram0_right := by decide +kernel

private def box19921_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram0_left.bind (run row19921Orientation.signs 19 0x321061526052b132502121303210b253215321303210215321303210215365b2b45121303210))).map Grid.toRows)
private def box19921_0_gram1_run0 : Option (Grid 12) := box19921_0_gram1_run0Rows.map Grid.ofRows
private theorem box19921_0_gram1_run0_eq : (box19921_0_gram0_left.bind (run row19921Orientation.signs 19 0x321061526052b132502121303210b253215321303210215321303210215365b2b45121303210)) = box19921_0_gram1_run0 := by decide +kernel

private theorem box19921_0_gram1_run : box19921_0_gram0_left.bind (run row19921Orientation.signs 19 0x321061526052b132502121303210b253215321303210215321303210215365b2b45121303210) = box19921_0_gram1_run0 :=
  box19921_0_gram1_run0_eq

private def box19921_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram1_run0 0 0 1 11 (74822520620459) false).map Grid.toRows)
private def box19921_0_gram1_left : Option (Grid 12) := box19921_0_gram1_leftRows.map Grid.ofRows
private theorem box19921_0_gram1_left_eq : splitChild? row19921Orientation.signs box19921_0_gram1_run0 0 0 1 11 (74822520620459) false = box19921_0_gram1_left := by decide +kernel

private def box19921_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram1_run0 0 0 1 11 (74822520620459) true).map Grid.toRows)
private def box19921_0_gram1_right : Option (Grid 12) := box19921_0_gram1_rightRows.map Grid.ofRows
private theorem box19921_0_gram1_right_eq : splitChild? row19921Orientation.signs box19921_0_gram1_run0 0 0 1 11 (74822520620459) true = box19921_0_gram1_right := by decide +kernel

private def box19921_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram1_left.bind (run row19921Orientation.signs 6 0xb15353b2b352b13232b1b231))).map Grid.toRows)
private def box19921_0_gram2_run0 : Option (Grid 12) := box19921_0_gram2_run0Rows.map Grid.ofRows
private theorem box19921_0_gram2_run0_eq : (box19921_0_gram1_left.bind (run row19921Orientation.signs 6 0xb15353b2b352b13232b1b231)) = box19921_0_gram2_run0 := by decide +kernel

private theorem box19921_0_gram2_run : box19921_0_gram1_left.bind (run row19921Orientation.signs 6 0xb15353b2b352b13232b1b231) = box19921_0_gram2_run0 :=
  box19921_0_gram2_run0_eq

def box19921_0_gram2 : Tree 12 := .close 6 0xb15353b2b352b13232b1b231
private theorem box19921_0_gram2_checked : box19921_0_gram2.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box19921_0_gram2_run (by decide +kernel)

private def box19921_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051))).map Grid.toRows)
private def box19921_0_gram3_run0 : Option (Grid 12) := box19921_0_gram3_run0Rows.map Grid.ofRows
private theorem box19921_0_gram3_run0_eq : (box19921_0_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051)) = box19921_0_gram3_run0 := by decide +kernel

private theorem box19921_0_gram3_run : box19921_0_gram1_right.bind (run row19921Orientation.signs 2 0xa1b7b051) = box19921_0_gram3_run0 :=
  box19921_0_gram3_run0_eq

private def box19921_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram3_run0 0 0 3 11 (-77400623840029) false).map Grid.toRows)
private def box19921_0_gram3_left : Option (Grid 12) := box19921_0_gram3_leftRows.map Grid.ofRows
private theorem box19921_0_gram3_left_eq : splitChild? row19921Orientation.signs box19921_0_gram3_run0 0 0 3 11 (-77400623840029) false = box19921_0_gram3_left := by decide +kernel

private def box19921_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram3_run0 0 0 3 11 (-77400623840029) true).map Grid.toRows)
private def box19921_0_gram3_right : Option (Grid 12) := box19921_0_gram3_rightRows.map Grid.ofRows
private theorem box19921_0_gram3_right_eq : splitChild? row19921Orientation.signs box19921_0_gram3_run0 0 0 3 11 (-77400623840029) true = box19921_0_gram3_right := by decide +kernel

private def box19921_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram3_left.bind (run row19921Orientation.signs 30 0x724172402130321021b642a661a4a2b372b370b3b253a253725361b2423164b021303210b3a721b643a561a4a5b360b264b0a3b7a1b5a5b3b073b253))).map Grid.toRows)
private def box19921_0_gram4_run0 : Option (Grid 12) := box19921_0_gram4_run0Rows.map Grid.ofRows
private theorem box19921_0_gram4_run0_eq : (box19921_0_gram3_left.bind (run row19921Orientation.signs 30 0x724172402130321021b642a661a4a2b372b370b3b253a253725361b2423164b021303210b3a721b643a561a4a5b360b264b0a3b7a1b5a5b3b073b253)) = box19921_0_gram4_run0 := by decide +kernel

private theorem box19921_0_gram4_run : box19921_0_gram3_left.bind (run row19921Orientation.signs 30 0x724172402130321021b642a661a4a2b372b370b3b253a253725361b2423164b021303210b3a721b643a561a4a5b360b264b0a3b7a1b5a5b3b073b253) = box19921_0_gram4_run0 :=
  box19921_0_gram4_run0_eq

def box19921_0_gram4 : Tree 12 := .close 30 0x724172402130321021b642a661a4a2b372b370b3b253a253725361b2423164b021303210b3a721b643a561a4a5b360b264b0a3b7a1b5a5b3b073b253
private theorem box19921_0_gram4_checked : box19921_0_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box19921_0_gram4_run (by decide +kernel)

private def box19921_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b3b253))).map Grid.toRows)
private def box19921_0_gram5_run0 : Option (Grid 12) := box19921_0_gram5_run0Rows.map Grid.ofRows
private theorem box19921_0_gram5_run0_eq : (box19921_0_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b3b253)) = box19921_0_gram5_run0 := by decide +kernel

private theorem box19921_0_gram5_run : box19921_0_gram3_right.bind (run row19921Orientation.signs 6 0xb152b2312130321021b3b253) = box19921_0_gram5_run0 :=
  box19921_0_gram5_run0_eq

def box19921_0_gram5 : Tree 12 := .close 6 0xb152b2312130321021b3b253
private theorem box19921_0_gram5_checked : box19921_0_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box19921_0_gram5_run (by decide +kernel)

def box19921_0_gram3 : Tree 12 := .split 2 0xa1b7b051 3 11 (-77400623840029) box19921_0_gram4 box19921_0_gram5
private theorem box19921_0_gram3_checked : box19921_0_gram3.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box19921_0_gram3_run box19921_0_gram3_left_eq box19921_0_gram3_right_eq box19921_0_gram4_checked box19921_0_gram5_checked

def box19921_0_gram1 : Tree 12 := .split 19 0x321061526052b132502121303210b253215321303210215321303210215365b2b45121303210 1 11 (74822520620459) box19921_0_gram2 box19921_0_gram3
private theorem box19921_0_gram1_checked : box19921_0_gram1.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box19921_0_gram1_run box19921_0_gram1_left_eq box19921_0_gram1_right_eq box19921_0_gram2_checked box19921_0_gram3_checked

private def box19921_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram0_right.bind (run row19921Orientation.signs 13 0x725361526052213032102153502121303210215365b221303210))).map Grid.toRows)
private def box19921_0_gram6_run0 : Option (Grid 12) := box19921_0_gram6_run0Rows.map Grid.ofRows
private theorem box19921_0_gram6_run0_eq : (box19921_0_gram0_right.bind (run row19921Orientation.signs 13 0x725361526052213032102153502121303210215365b221303210)) = box19921_0_gram6_run0 := by decide +kernel

private theorem box19921_0_gram6_run : box19921_0_gram0_right.bind (run row19921Orientation.signs 13 0x725361526052213032102153502121303210215365b221303210) = box19921_0_gram6_run0 :=
  box19921_0_gram6_run0_eq

private def box19921_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram6_run0 0 0 1 11 (161045625556681) false).map Grid.toRows)
private def box19921_0_gram6_left : Option (Grid 12) := box19921_0_gram6_leftRows.map Grid.ofRows
private theorem box19921_0_gram6_left_eq : splitChild? row19921Orientation.signs box19921_0_gram6_run0 0 0 1 11 (161045625556681) false = box19921_0_gram6_left := by decide +kernel

private def box19921_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram6_run0 0 0 1 11 (161045625556681) true).map Grid.toRows)
private def box19921_0_gram6_right : Option (Grid 12) := box19921_0_gram6_rightRows.map Grid.ofRows
private theorem box19921_0_gram6_right_eq : splitChild? row19921Orientation.signs box19921_0_gram6_run0 0 0 1 11 (161045625556681) true = box19921_0_gram6_right := by decide +kernel

private def box19921_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram6_left.bind (run row19921Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19921_0_gram7_run0 : Option (Grid 12) := box19921_0_gram7_run0Rows.map Grid.ofRows
private theorem box19921_0_gram7_run0_eq : (box19921_0_gram6_left.bind (run row19921Orientation.signs 1 0xb051)) = box19921_0_gram7_run0 := by decide +kernel

private theorem box19921_0_gram7_run : box19921_0_gram6_left.bind (run row19921Orientation.signs 1 0xb051) = box19921_0_gram7_run0 :=
  box19921_0_gram7_run0_eq

private def box19921_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram7_run0 0 0 3 11 (-77400623840029) false).map Grid.toRows)
private def box19921_0_gram7_left : Option (Grid 12) := box19921_0_gram7_leftRows.map Grid.ofRows
private theorem box19921_0_gram7_left_eq : splitChild? row19921Orientation.signs box19921_0_gram7_run0 0 0 3 11 (-77400623840029) false = box19921_0_gram7_left := by decide +kernel

private def box19921_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_0_gram7_run0 0 0 3 11 (-77400623840029) true).map Grid.toRows)
private def box19921_0_gram7_right : Option (Grid 12) := box19921_0_gram7_rightRows.map Grid.ofRows
private theorem box19921_0_gram7_right_eq : splitChild? row19921Orientation.signs box19921_0_gram7_run0 0 0 3 11 (-77400623840029) true = box19921_0_gram7_right := by decide +kernel

private def box19921_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram7_left.bind (run row19921Orientation.signs 26 0x724174212130321042a6217472b3a2537240a3b7b3a742a6a5b370b3b253a253423164b0a3b7b3a743a5a5b360b2a3b7b073b253))).map Grid.toRows)
private def box19921_0_gram8_run0 : Option (Grid 12) := box19921_0_gram8_run0Rows.map Grid.ofRows
private theorem box19921_0_gram8_run0_eq : (box19921_0_gram7_left.bind (run row19921Orientation.signs 26 0x724174212130321042a6217472b3a2537240a3b7b3a742a6a5b370b3b253a253423164b0a3b7b3a743a5a5b360b2a3b7b073b253)) = box19921_0_gram8_run0 := by decide +kernel

private theorem box19921_0_gram8_run : box19921_0_gram7_left.bind (run row19921Orientation.signs 26 0x724174212130321042a6217472b3a2537240a3b7b3a742a6a5b370b3b253a253423164b0a3b7b3a743a5a5b360b2a3b7b073b253) = box19921_0_gram8_run0 :=
  box19921_0_gram8_run0_eq

def box19921_0_gram8 : Tree 12 := .close 26 0x724174212130321042a6217472b3a2537240a3b7b3a742a6a5b370b3b253a253423164b0a3b7b3a743a5a5b360b2a3b7b073b253
private theorem box19921_0_gram8_checked : box19921_0_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box19921_0_gram8_run (by decide +kernel)

private def box19921_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram7_right.bind (run row19921Orientation.signs 32 0xb621618081602130321086b921b681b5617476a3604264714231a3b742a643a5647561a476a385a364a3a253a15363b261b260b263b8b3a8a3b743a5a175a8b3a5b3b073b253))).map Grid.toRows)
private def box19921_0_gram9_run0 : Option (Grid 12) := box19921_0_gram9_run0Rows.map Grid.ofRows
private theorem box19921_0_gram9_run0_eq : (box19921_0_gram7_right.bind (run row19921Orientation.signs 32 0xb621618081602130321086b921b681b5617476a3604264714231a3b742a643a5647561a476a385a364a3a253a15363b261b260b263b8b3a8a3b743a5a175a8b3a5b3b073b253)) = box19921_0_gram9_run0 := by decide +kernel

private def box19921_0_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram9_run0.bind (run row19921Orientation.signs 3 0xb62161808160))).map Grid.toRows)
private def box19921_0_gram9_run32 : Option (Grid 12) := box19921_0_gram9_run32Rows.map Grid.ofRows
private theorem box19921_0_gram9_run32_eq : (box19921_0_gram9_run0.bind (run row19921Orientation.signs 3 0xb62161808160)) = box19921_0_gram9_run32 := by decide +kernel

private theorem box19921_0_gram9_run : box19921_0_gram7_right.bind (run row19921Orientation.signs 35 0xb621618081602130321086b921b681b5617476a3604264714231a3b742a643a5647561a476a385a364a3a253a15363b261b260b263b8b3a8a3b743a5a175a8b3a5b3b073b253) = box19921_0_gram9_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0xb621618081602130321086b921b681b5617476a3604264714231a3b742a643a5647561a476a385a364a3a253a15363b261b260b263b8b3a8a3b743a5a175a8b3a5b3b073b253 box19921_0_gram9_run0_eq (box19921_0_gram9_run32_eq)

def box19921_0_gram9 : Tree 12 := .close 35 0xb621618081602130321086b921b681b5617476a3604264714231a3b742a643a5647561a476a385a364a3a253a15363b261b260b263b8b3a8a3b743a5a175a8b3a5b3b073b253
private theorem box19921_0_gram9_checked : box19921_0_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box19921_0_gram9_run (by decide +kernel)

def box19921_0_gram7 : Tree 12 := .split 1 0xb051 3 11 (-77400623840029) box19921_0_gram8 box19921_0_gram9
private theorem box19921_0_gram7_checked : box19921_0_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box19921_0_gram7_run box19921_0_gram7_left_eq box19921_0_gram7_right_eq box19921_0_gram8_checked box19921_0_gram9_checked

private def box19921_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_0_gram6_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_0_gram10_run0 : Option (Grid 12) := box19921_0_gram10_run0Rows.map Grid.ofRows
private theorem box19921_0_gram10_run0_eq : (box19921_0_gram6_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_0_gram10_run0 := by decide +kernel

private theorem box19921_0_gram10_run : box19921_0_gram6_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_0_gram10_run0 :=
  box19921_0_gram10_run0_eq

def box19921_0_gram10 : Tree 12 := .close 1 0xb031
private theorem box19921_0_gram10_checked : box19921_0_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box19921_0_gram10_run (by decide +kernel)

def box19921_0_gram6 : Tree 12 := .split 13 0x725361526052213032102153502121303210215365b221303210 1 11 (161045625556681) box19921_0_gram7 box19921_0_gram10
private theorem box19921_0_gram6_checked : box19921_0_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_0_gram6_run box19921_0_gram6_left_eq box19921_0_gram6_right_eq box19921_0_gram7_checked box19921_0_gram10_checked

def box19921_0_gram0 : Tree 12 := .split 27 0xb3a72153a532a3b7b3a7a2b3b25321303210a3b7b3a721303210a3b7b3a7b2652153a3b7b3a74251723021303210b3a8705421535471 1 11 (117933932067917) box19921_0_gram1 box19921_0_gram6
private theorem box19921_0_gram0_checked : box19921_0_gram0.checkToFrom row19921Orientation.signs (fun _ => false) box19921_0_start = true :=
  Tree.checkToFrom_split_eq box19921_0_gram0_run box19921_0_gram0_left_eq box19921_0_gram0_right_eq box19921_0_gram1_checked box19921_0_gram6_checked

def box19921_0 : CoherenceTree 12 := .box box19921_0_gram0

theorem box19921_0_checked : box19921_0.withAngles row19921Pattern row19921Orientation.signs row19921Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19921Pattern) (s := row19921Orientation.signs) (cuts := row19921Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box19921_0_gram0)
    box19921_0_start_eq box19921_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
