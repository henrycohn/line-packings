module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box12.Bounds

/-! # Gram checks for row 19921 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram3_left.bind (run row19921Orientation.signs 13 0x87b3a5b3b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a772a3a3b7))).map Grid.toRows)
private def box19921_12_gram4_run0 : Option (Grid 12) := box19921_12_gram4_run0Rows.map Grid.ofRows
private theorem box19921_12_gram4_run0_eq : (box19921_12_gram3_left.bind (run row19921Orientation.signs 13 0x87b3a5b3b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a772a3a3b7)) = box19921_12_gram4_run0 := by decide +kernel

private theorem box19921_12_gram4_run : box19921_12_gram3_left.bind (run row19921Orientation.signs 13 0x87b3a5b3b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a772a3a3b7) = box19921_12_gram4_run0 :=
  box19921_12_gram4_run0_eq

private def box19921_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram4_run0 0 0 1 11 (92997719735621) false).map Grid.toRows)
private def box19921_12_gram4_left : Option (Grid 12) := box19921_12_gram4_leftRows.map Grid.ofRows
private theorem box19921_12_gram4_left_eq : splitChild? row19921Orientation.signs box19921_12_gram4_run0 0 0 1 11 (92997719735621) false = box19921_12_gram4_left := by decide +kernel

private def box19921_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram4_run0 0 0 1 11 (92997719735621) true).map Grid.toRows)
private def box19921_12_gram4_right : Option (Grid 12) := box19921_12_gram4_rightRows.map Grid.ofRows
private theorem box19921_12_gram4_right_eq : splitChild? row19921Orientation.signs box19921_12_gram4_run0 0 0 1 11 (92997719735621) true = box19921_12_gram4_right := by decide +kernel

private def box19921_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram4_left.bind (run row19921Orientation.signs 32 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a776b160b164b061a472b372536052502164b061b02130321063a821b5b073b253615270a365b26052b25150212130321021b5a0b3b253b4a1a051a1b7a1b5b051))).map Grid.toRows)
private def box19921_12_gram5_run0 : Option (Grid 12) := box19921_12_gram5_run0Rows.map Grid.ofRows
private theorem box19921_12_gram5_run0_eq : (box19921_12_gram4_left.bind (run row19921Orientation.signs 32 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a776b160b164b061a472b372536052502164b061b02130321063a821b5b073b253615270a365b26052b25150212130321021b5a0b3b253b4a1a051a1b7a1b5b051)) = box19921_12_gram5_run0 := by decide +kernel

private def box19921_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram5_run0.bind (run row19921Orientation.signs 32 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a7))).map Grid.toRows)
private def box19921_12_gram5_run32 : Option (Grid 12) := box19921_12_gram5_run32Rows.map Grid.ofRows
private theorem box19921_12_gram5_run32_eq : (box19921_12_gram5_run0.bind (run row19921Orientation.signs 32 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a7)) = box19921_12_gram5_run32 := by decide +kernel

private def box19921_12_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram5_run32.bind (run row19921Orientation.signs 29 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4))).map Grid.toRows)
private def box19921_12_gram5_run64 : Option (Grid 12) := box19921_12_gram5_run64Rows.map Grid.ofRows
private theorem box19921_12_gram5_run64_eq : (box19921_12_gram5_run32.bind (run row19921Orientation.signs 29 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4)) = box19921_12_gram5_run64 := by decide +kernel

private theorem box19921_12_gram5_run : box19921_12_gram4_left.bind (run row19921Orientation.signs 93 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a776b160b164b061a472b372536052502164b061b02130321063a821b5b073b253615270a365b26052b25150212130321021b5a0b3b253b4a1a051a1b7a1b5b051) = box19921_12_gram5_run64 :=
  run_from_eq row19921Orientation.signs 32 61 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a776b160b164b061a472b372536052502164b061b02130321063a821b5b073b253615270a365b26052b25150212130321021b5a0b3b253b4a1a051a1b7a1b5b051 box19921_12_gram5_run0_eq (run_from_eq row19921Orientation.signs 32 29 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a7 box19921_12_gram5_run32_eq (box19921_12_gram5_run64_eq))

private def box19921_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram5_run64 0 0 1 11 (81929460027094) false).map Grid.toRows)
private def box19921_12_gram5_left : Option (Grid 12) := box19921_12_gram5_leftRows.map Grid.ofRows
private theorem box19921_12_gram5_left_eq : splitChild? row19921Orientation.signs box19921_12_gram5_run64 0 0 1 11 (81929460027094) false = box19921_12_gram5_left := by decide +kernel

private def box19921_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram5_run64 0 0 1 11 (81929460027094) true).map Grid.toRows)
private def box19921_12_gram5_right : Option (Grid 12) := box19921_12_gram5_rightRows.map Grid.ofRows
private theorem box19921_12_gram5_right_eq : splitChild? row19921Orientation.signs box19921_12_gram5_run64 0 0 1 11 (81929460027094) true = box19921_12_gram5_right := by decide +kernel

private def box19921_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram5_left.bind (run row19921Orientation.signs 2 0xb051b031))).map Grid.toRows)
private def box19921_12_gram6_run0 : Option (Grid 12) := box19921_12_gram6_run0Rows.map Grid.ofRows
private theorem box19921_12_gram6_run0_eq : (box19921_12_gram5_left.bind (run row19921Orientation.signs 2 0xb051b031)) = box19921_12_gram6_run0 := by decide +kernel

private theorem box19921_12_gram6_run : box19921_12_gram5_left.bind (run row19921Orientation.signs 2 0xb051b031) = box19921_12_gram6_run0 :=
  box19921_12_gram6_run0_eq

def box19921_12_gram6 : Tree 12 := .close 2 0xb051b031
private theorem box19921_12_gram6_checked : box19921_12_gram6.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram5_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram6_run (by decide +kernel)

private def box19921_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram5_right.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b150b1423163b063a742a661a4b073a26343a26152653276b164b1b4a1423163b0a1b763a742a661a470b3a26343a261526052653276b164b150b1b4a1b0514231))).map Grid.toRows)
private def box19921_12_gram7_run0 : Option (Grid 12) := box19921_12_gram7_run0Rows.map Grid.ofRows
private theorem box19921_12_gram7_run0_eq : (box19921_12_gram5_right.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b150b1423163b063a742a661a4b073a26343a26152653276b164b1b4a1423163b0a1b763a742a661a470b3a26343a261526052653276b164b150b1b4a1b0514231)) = box19921_12_gram7_run0 := by decide +kernel

private def box19921_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram7_run0.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b1))).map Grid.toRows)
private def box19921_12_gram7_run32 : Option (Grid 12) := box19921_12_gram7_run32Rows.map Grid.ofRows
private theorem box19921_12_gram7_run32_eq : (box19921_12_gram7_run0.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b1)) = box19921_12_gram7_run32 := by decide +kernel

private def box19921_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram7_run32.bind (run row19921Orientation.signs 18 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263))).map Grid.toRows)
private def box19921_12_gram7_run64 : Option (Grid 12) := box19921_12_gram7_run64Rows.map Grid.ofRows
private theorem box19921_12_gram7_run64_eq : (box19921_12_gram7_run32.bind (run row19921Orientation.signs 18 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263)) = box19921_12_gram7_run64 := by decide +kernel

private theorem box19921_12_gram7_run : box19921_12_gram5_right.bind (run row19921Orientation.signs 82 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b150b1423163b063a742a661a4b073a26343a26152653276b164b1b4a1423163b0a1b763a742a661a470b3a26343a261526052653276b164b150b1b4a1b0514231) = box19921_12_gram7_run64 :=
  run_from_eq row19921Orientation.signs 32 50 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b150b1423163b063a742a661a4b073a26343a26152653276b164b1b4a1423163b0a1b763a742a661a470b3a26343a261526052653276b164b150b1b4a1b0514231 box19921_12_gram7_run0_eq (run_from_eq row19921Orientation.signs 32 18 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b1 box19921_12_gram7_run32_eq (box19921_12_gram7_run64_eq))

def box19921_12_gram7 : Tree 12 := .close 82 0xa342423143212130321042a621a4a263a25363b243a242312130321063a742a621a4a263a25363b243a276b142312130321063a742a661a421a4a263b253a25343a276b164b14231b42163b02130321063a742a661a421a4a26361526052653276b164b150b1423163b063a742a661a4b073a26343a26152653276b164b1b4a1423163b0a1b763a742a661a470b3a26343a261526052653276b164b150b1b4a1b0514231
private theorem box19921_12_gram7_checked : box19921_12_gram7.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram5_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram7_run (by decide +kernel)

def box19921_12_gram5 : Tree 12 := .split 93 0x63a742a661a4a26343a276b164b1423163b0321063a742a661a4a263a25343a261526052653276b164b1502163b02130321063a742a621b561a4a263b253a25361526052653276b164b150212130321063a761a46152653276b164b163b02130321021b561a4b2536152605265324271502163b02130321063a776b160b164b061a472b372536052502164b061b02130321063a821b5b073b253615270a365b26052b25150212130321021b5a0b3b253b4a1a051a1b7a1b5b051 1 11 (81929460027094) box19921_12_gram6 box19921_12_gram7
private theorem box19921_12_gram5_checked : box19921_12_gram5.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram5_run box19921_12_gram5_left_eq box19921_12_gram5_right_eq box19921_12_gram6_checked box19921_12_gram7_checked

private theorem box19921_12_gram8_run : box19921_12_gram4_right.bind (run row19921Orientation.signs 0 0x0) = box19921_12_gram4_right :=
  run_from_zero row19921Orientation.signs 0 box19921_12_gram4_right

private def box19921_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram4_right 0 0 1 11 (104065979444148) false).map Grid.toRows)
private def box19921_12_gram8_left : Option (Grid 12) := box19921_12_gram8_leftRows.map Grid.ofRows
private theorem box19921_12_gram8_left_eq : splitChild? row19921Orientation.signs box19921_12_gram4_right 0 0 1 11 (104065979444148) false = box19921_12_gram8_left := by decide +kernel

private def box19921_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram4_right 0 0 1 11 (104065979444148) true).map Grid.toRows)
private def box19921_12_gram8_right : Option (Grid 12) := box19921_12_gram8_rightRows.map Grid.ofRows
private theorem box19921_12_gram8_right_eq : splitChild? row19921Orientation.signs box19921_12_gram4_right 0 0 1 11 (104065979444148) true = box19921_12_gram8_right := by decide +kernel

private def box19921_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram8_left.bind (run row19921Orientation.signs 18 0x60b163a061a464b0a0b3b0736152605250b170b3b07365b2a05170b8a1b7a1b5b451b051))).map Grid.toRows)
private def box19921_12_gram9_run0 : Option (Grid 12) := box19921_12_gram9_run0Rows.map Grid.ofRows
private theorem box19921_12_gram9_run0_eq : (box19921_12_gram8_left.bind (run row19921Orientation.signs 18 0x60b163a061a464b0a0b3b0736152605250b170b3b07365b2a05170b8a1b7a1b5b451b051)) = box19921_12_gram9_run0 := by decide +kernel

private theorem box19921_12_gram9_run : box19921_12_gram8_left.bind (run row19921Orientation.signs 18 0x60b163a061a464b0a0b3b0736152605250b170b3b07365b2a05170b8a1b7a1b5b451b051) = box19921_12_gram9_run0 :=
  box19921_12_gram9_run0_eq

private def box19921_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram9_run0 0 0 3 11 (-96276351259205) false).map Grid.toRows)
private def box19921_12_gram9_left : Option (Grid 12) := box19921_12_gram9_leftRows.map Grid.ofRows
private theorem box19921_12_gram9_left_eq : splitChild? row19921Orientation.signs box19921_12_gram9_run0 0 0 3 11 (-96276351259205) false = box19921_12_gram9_left := by decide +kernel

private def box19921_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram9_run0 0 0 3 11 (-96276351259205) true).map Grid.toRows)
private def box19921_12_gram9_right : Option (Grid 12) := box19921_12_gram9_rightRows.map Grid.ofRows
private theorem box19921_12_gram9_right_eq : splitChild? row19921Orientation.signs box19921_12_gram9_run0 0 0 3 11 (-96276351259205) true = box19921_12_gram9_right := by decide +kernel

private def box19921_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram9_left.bind (run row19921Orientation.signs 14 0xa1b5a5b3b073b2536052a3b7b3a7a3b7b3a7a3b7b3a750b1a3b7b073))).map Grid.toRows)
private def box19921_12_gram10_run0 : Option (Grid 12) := box19921_12_gram10_run0Rows.map Grid.ofRows
private theorem box19921_12_gram10_run0_eq : (box19921_12_gram9_left.bind (run row19921Orientation.signs 14 0xa1b5a5b3b073b2536052a3b7b3a7a3b7b3a7a3b7b3a750b1a3b7b073)) = box19921_12_gram10_run0 := by decide +kernel

private theorem box19921_12_gram10_run : box19921_12_gram9_left.bind (run row19921Orientation.signs 14 0xa1b5a5b3b073b2536052a3b7b3a7a3b7b3a7a3b7b3a750b1a3b7b073) = box19921_12_gram10_run0 :=
  box19921_12_gram10_run0_eq

private def box19921_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram10_run0 0 0 1 11 (98531849589884) false).map Grid.toRows)
private def box19921_12_gram10_left : Option (Grid 12) := box19921_12_gram10_leftRows.map Grid.ofRows
private theorem box19921_12_gram10_left_eq : splitChild? row19921Orientation.signs box19921_12_gram10_run0 0 0 1 11 (98531849589884) false = box19921_12_gram10_left := by decide +kernel

private def box19921_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram10_run0 0 0 1 11 (98531849589884) true).map Grid.toRows)
private def box19921_12_gram10_right : Option (Grid 12) := box19921_12_gram10_rightRows.map Grid.ofRows
private theorem box19921_12_gram10_right_eq : splitChild? row19921Orientation.signs box19921_12_gram10_run0 0 0 1 11 (98531849589884) true = box19921_12_gram10_right := by decide +kernel

private def box19921_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram10_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a26320321042a621b5a263b253a25360b1427163b021306320321021b561a472b3b25364b160b1b4a1b25121303210a1b7a1b521b561a464b1b45161b0))).map Grid.toRows)
private def box19921_12_gram11_run0 : Option (Grid 12) := box19921_12_gram11_run0Rows.map Grid.ofRows
private theorem box19921_12_gram11_run0_eq : (box19921_12_gram10_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a263a25343a26320321042a621b5a263b253a25360b1427163b021306320321021b561a472b3b25364b160b1b4a1b25121303210a1b7a1b521b561a464b1b45161b0)) = box19921_12_gram11_run0 := by decide +kernel

private def box19921_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram11_run0.bind (run row19921Orientation.signs 8 0xa342423143212130321042a621a4a263))).map Grid.toRows)
private def box19921_12_gram11_run32 : Option (Grid 12) := box19921_12_gram11_run32Rows.map Grid.ofRows
private theorem box19921_12_gram11_run32_eq : (box19921_12_gram11_run0.bind (run row19921Orientation.signs 8 0xa342423143212130321042a621a4a263)) = box19921_12_gram11_run32 := by decide +kernel

private theorem box19921_12_gram11_run : box19921_12_gram10_left.bind (run row19921Orientation.signs 40 0xa342423143212130321042a621a4a263a25343a26320321042a621b5a263b253a25360b1427163b021306320321021b561a472b3b25364b160b1b4a1b25121303210a1b7a1b521b561a464b1b45161b0) = box19921_12_gram11_run32 :=
  run_from_eq row19921Orientation.signs 32 8 0xa342423143212130321042a621a4a263a25343a26320321042a621b5a263b253a25360b1427163b021306320321021b561a472b3b25364b160b1b4a1b25121303210a1b7a1b521b561a464b1b45161b0 box19921_12_gram11_run0_eq (box19921_12_gram11_run32_eq)

def box19921_12_gram11 : Tree 12 := .close 40 0xa342423143212130321042a621a4a263a25343a26320321042a621b5a263b253a25360b1427163b021306320321021b561a472b3b25364b160b1b4a1b25121303210a1b7a1b521b561a464b1b45161b0
private theorem box19921_12_gram11_checked : box19921_12_gram11.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram11_run (by decide +kernel)

private def box19921_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram10_right.bind (run row19921Orientation.signs 32 0x2130321021b5b25321306320321021b5b25360b12130321021b561a4b25364b12130321021b561a4b25364b1b4512130321061a464b1547161b021303210a1b7a1b521b5a5b3605275b153b150b1b051))).map Grid.toRows)
private def box19921_12_gram12_run0 : Option (Grid 12) := box19921_12_gram12_run0Rows.map Grid.ofRows
private theorem box19921_12_gram12_run0_eq : (box19921_12_gram10_right.bind (run row19921Orientation.signs 32 0x2130321021b5b25321306320321021b5b25360b12130321021b561a4b25364b12130321021b561a4b25364b1b4512130321061a464b1547161b021303210a1b7a1b521b5a5b3605275b153b150b1b051)) = box19921_12_gram12_run0 := by decide +kernel

private def box19921_12_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram12_run0.bind (run row19921Orientation.signs 8 0x2130321021b5b25321306320321021b5))).map Grid.toRows)
private def box19921_12_gram12_run32 : Option (Grid 12) := box19921_12_gram12_run32Rows.map Grid.ofRows
private theorem box19921_12_gram12_run32_eq : (box19921_12_gram12_run0.bind (run row19921Orientation.signs 8 0x2130321021b5b25321306320321021b5)) = box19921_12_gram12_run32 := by decide +kernel

private theorem box19921_12_gram12_run : box19921_12_gram10_right.bind (run row19921Orientation.signs 40 0x2130321021b5b25321306320321021b5b25360b12130321021b561a4b25364b12130321021b561a4b25364b1b4512130321061a464b1547161b021303210a1b7a1b521b5a5b3605275b153b150b1b051) = box19921_12_gram12_run32 :=
  run_from_eq row19921Orientation.signs 32 8 0x2130321021b5b25321306320321021b5b25360b12130321021b561a4b25364b12130321021b561a4b25364b1b4512130321061a464b1547161b021303210a1b7a1b521b5a5b3605275b153b150b1b051 box19921_12_gram12_run0_eq (box19921_12_gram12_run32_eq)

private def box19921_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram12_run32 0 0 3 11 (-99710743718423) false).map Grid.toRows)
private def box19921_12_gram12_left : Option (Grid 12) := box19921_12_gram12_leftRows.map Grid.ofRows
private theorem box19921_12_gram12_left_eq : splitChild? row19921Orientation.signs box19921_12_gram12_run32 0 0 3 11 (-99710743718423) false = box19921_12_gram12_left := by decide +kernel

private def box19921_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram12_run32 0 0 3 11 (-99710743718423) true).map Grid.toRows)
private def box19921_12_gram12_right : Option (Grid 12) := box19921_12_gram12_rightRows.map Grid.ofRows
private theorem box19921_12_gram12_right_eq : splitChild? row19921Orientation.signs box19921_12_gram12_run32 0 0 3 11 (-99710743718423) true = box19921_12_gram12_right := by decide +kernel

private def box19921_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram12_left.bind (run row19921Orientation.signs 32 0xa432423143212130321042a621a4a1b3a263a25343a24231213063203210b3a742a621b543a5a5b3a263b253a25354b163b160b1b4a163b0a3b761a4a1b3b07353b1))).map Grid.toRows)
private def box19921_12_gram13_run0 : Option (Grid 12) := box19921_12_gram13_run0Rows.map Grid.ofRows
private theorem box19921_12_gram13_run0_eq : (box19921_12_gram12_left.bind (run row19921Orientation.signs 32 0xa432423143212130321042a621a4a1b3a263a25343a24231213063203210b3a742a621b543a5a5b3a263b253a25354b163b160b1b4a163b0a3b761a4a1b3b07353b1)) = box19921_12_gram13_run0 := by decide +kernel

private def box19921_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram13_run0.bind (run row19921Orientation.signs 1 0xa432))).map Grid.toRows)
private def box19921_12_gram13_run32 : Option (Grid 12) := box19921_12_gram13_run32Rows.map Grid.ofRows
private theorem box19921_12_gram13_run32_eq : (box19921_12_gram13_run0.bind (run row19921Orientation.signs 1 0xa432)) = box19921_12_gram13_run32 := by decide +kernel

private theorem box19921_12_gram13_run : box19921_12_gram12_left.bind (run row19921Orientation.signs 33 0xa432423143212130321042a621a4a1b3a263a25343a24231213063203210b3a742a621b543a5a5b3a263b253a25354b163b160b1b4a163b0a3b761a4a1b3b07353b1) = box19921_12_gram13_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0xa432423143212130321042a621a4a1b3a263a25343a24231213063203210b3a742a621b543a5a5b3a263b253a25354b163b160b1b4a163b0a3b761a4a1b3b07353b1 box19921_12_gram13_run0_eq (box19921_12_gram13_run32_eq)

def box19921_12_gram13 : Tree 12 := .close 33 0xa432423143212130321042a621a4a1b3a263a25343a24231213063203210b3a742a621b543a5a5b3a263b253a25354b163b160b1b4a163b0a3b761a4a1b3b07353b1
private theorem box19921_12_gram13_checked : box19921_12_gram13.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram13_run (by decide +kernel)

private def box19921_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram12_right.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321043ba42a621a4a263a2534271b42121306320321043a742a621b572b3a263b253a253725360b1b4a121303210a3b7a1b7a1b521b561a4a5b3a1b371b3b073b25353b163b0))).map Grid.toRows)
private def box19921_12_gram14_run0 : Option (Grid 12) := box19921_12_gram14_run0Rows.map Grid.ofRows
private theorem box19921_12_gram14_run0_eq : (box19921_12_gram12_right.bind (run row19921Orientation.signs 32 0xa24343a2423143212130321043ba42a621a4a263a2534271b42121306320321043a742a621b572b3a263b253a253725360b1b4a121303210a3b7a1b7a1b521b561a4a5b3a1b371b3b073b25353b163b0)) = box19921_12_gram14_run0 := by decide +kernel

private def box19921_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram14_run0.bind (run row19921Orientation.signs 8 0xa24343a2423143212130321043ba42a6))).map Grid.toRows)
private def box19921_12_gram14_run32 : Option (Grid 12) := box19921_12_gram14_run32Rows.map Grid.ofRows
private theorem box19921_12_gram14_run32_eq : (box19921_12_gram14_run0.bind (run row19921Orientation.signs 8 0xa24343a2423143212130321043ba42a6)) = box19921_12_gram14_run32 := by decide +kernel

private theorem box19921_12_gram14_run : box19921_12_gram12_right.bind (run row19921Orientation.signs 40 0xa24343a2423143212130321043ba42a621a4a263a2534271b42121306320321043a742a621b572b3a263b253a253725360b1b4a121303210a3b7a1b7a1b521b561a4a5b3a1b371b3b073b25353b163b0) = box19921_12_gram14_run32 :=
  run_from_eq row19921Orientation.signs 32 8 0xa24343a2423143212130321043ba42a621a4a263a2534271b42121306320321043a742a621b572b3a263b253a253725360b1b4a121303210a3b7a1b7a1b521b561a4a5b3a1b371b3b073b25353b163b0 box19921_12_gram14_run0_eq (box19921_12_gram14_run32_eq)

def box19921_12_gram14 : Tree 12 := .close 40 0xa24343a2423143212130321043ba42a621a4a263a2534271b42121306320321043a742a621b572b3a263b253a253725360b1b4a121303210a3b7a1b7a1b521b561a4a5b3a1b371b3b073b25353b163b0
private theorem box19921_12_gram14_checked : box19921_12_gram14.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram14_run (by decide +kernel)

def box19921_12_gram12 : Tree 12 := .split 40 0x2130321021b5b25321306320321021b5b25360b12130321021b561a4b25364b12130321021b561a4b25364b1b4512130321061a464b1547161b021303210a1b7a1b521b5a5b3605275b153b150b1b051 3 11 (-99710743718423) box19921_12_gram13 box19921_12_gram14
private theorem box19921_12_gram12_checked : box19921_12_gram12.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram12_run box19921_12_gram12_left_eq box19921_12_gram12_right_eq box19921_12_gram13_checked box19921_12_gram14_checked

def box19921_12_gram10 : Tree 12 := .split 14 0xa1b5a5b3b073b2536052a3b7b3a7a3b7b3a7a3b7b3a750b1a3b7b073 1 11 (98531849589884) box19921_12_gram11 box19921_12_gram12
private theorem box19921_12_gram10_checked : box19921_12_gram10.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram10_run box19921_12_gram10_left_eq box19921_12_gram10_right_eq box19921_12_gram11_checked box19921_12_gram12_checked

private def box19921_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram9_right.bind (run row19921Orientation.signs 32 0xa342423143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25360b16320321061a464b160b161a461b264b1b4a163b061b021303210a3b7a1b521b5a5b3b073b253))).map Grid.toRows)
private def box19921_12_gram15_run0 : Option (Grid 12) := box19921_12_gram15_run0Rows.map Grid.ofRows
private theorem box19921_12_gram15_run0_eq : (box19921_12_gram9_right.bind (run row19921Orientation.signs 32 0xa342423143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25360b16320321061a464b160b161a461b264b1b4a163b061b021303210a3b7a1b521b5a5b3b073b253)) = box19921_12_gram15_run0 := by decide +kernel

private def box19921_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram15_run0.bind (run row19921Orientation.signs 6 0xa342423143212130321043ba))).map Grid.toRows)
private def box19921_12_gram15_run32 : Option (Grid 12) := box19921_12_gram15_run32Rows.map Grid.ofRows
private theorem box19921_12_gram15_run32_eq : (box19921_12_gram15_run0.bind (run row19921Orientation.signs 6 0xa342423143212130321043ba)) = box19921_12_gram15_run32 := by decide +kernel

private theorem box19921_12_gram15_run : box19921_12_gram9_right.bind (run row19921Orientation.signs 38 0xa342423143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25360b16320321061a464b160b161a461b264b1b4a163b061b021303210a3b7a1b521b5a5b3b073b253) = box19921_12_gram15_run32 :=
  run_from_eq row19921Orientation.signs 32 6 0xa342423143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25360b16320321061a464b160b161a461b264b1b4a163b061b021303210a3b7a1b521b5a5b3b073b253 box19921_12_gram15_run0_eq (box19921_12_gram15_run32_eq)

def box19921_12_gram15 : Tree 12 := .close 38 0xa342423143212130321043ba42a6a263a253b42121306320321042a621b5a263b253a25360b16320321061a464b160b161a461b264b1b4a163b061b021303210a3b7a1b521b5a5b3b073b253
private theorem box19921_12_gram15_checked : box19921_12_gram15.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram15_run (by decide +kernel)

def box19921_12_gram9 : Tree 12 := .split 18 0x60b163a061a464b0a0b3b0736152605250b170b3b07365b2a05170b8a1b7a1b5b451b051 3 11 (-96276351259205) box19921_12_gram10 box19921_12_gram15
private theorem box19921_12_gram9_checked : box19921_12_gram9.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram9_run box19921_12_gram9_left_eq box19921_12_gram9_right_eq box19921_12_gram10_checked box19921_12_gram15_checked

private def box19921_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram8_right.bind (run row19921Orientation.signs 4 0x70b3b07370b8b051))).map Grid.toRows)
private def box19921_12_gram16_run0 : Option (Grid 12) := box19921_12_gram16_run0Rows.map Grid.ofRows
private theorem box19921_12_gram16_run0_eq : (box19921_12_gram8_right.bind (run row19921Orientation.signs 4 0x70b3b07370b8b051)) = box19921_12_gram16_run0 := by decide +kernel

private theorem box19921_12_gram16_run : box19921_12_gram8_right.bind (run row19921Orientation.signs 4 0x70b3b07370b8b051) = box19921_12_gram16_run0 :=
  box19921_12_gram16_run0_eq

private def box19921_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram16_run0 0 0 3 11 (-96276351259205) false).map Grid.toRows)
private def box19921_12_gram16_left : Option (Grid 12) := box19921_12_gram16_leftRows.map Grid.ofRows
private theorem box19921_12_gram16_left_eq : splitChild? row19921Orientation.signs box19921_12_gram16_run0 0 0 3 11 (-96276351259205) false = box19921_12_gram16_left := by decide +kernel

private def box19921_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram16_run0 0 0 3 11 (-96276351259205) true).map Grid.toRows)
private def box19921_12_gram16_right : Option (Grid 12) := box19921_12_gram16_rightRows.map Grid.ofRows
private theorem box19921_12_gram16_right_eq : splitChild? row19921Orientation.signs box19921_12_gram16_run0 0 0 3 11 (-96276351259205) true = box19921_12_gram16_right := by decide +kernel

private def box19921_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram16_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b163b153b142b1b4a1547121303210a3b7b3a761a4a5b3a1b371b3b253215353b164b063b021303210a3b7b3a7b4a163a8a3b7a8b3a1b32153605253b150b1b031))).map Grid.toRows)
private def box19921_12_gram17_run0 : Option (Grid 12) := box19921_12_gram17_run0Rows.map Grid.ofRows
private theorem box19921_12_gram17_run0_eq : (box19921_12_gram16_left.bind (run row19921Orientation.signs 32 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b163b153b142b1b4a1547121303210a3b7b3a761a4a5b3a1b371b3b253215353b164b063b021303210a3b7b3a7b4a163a8a3b7a8b3a1b32153605253b150b1b031)) = box19921_12_gram17_run0 := by decide +kernel

private def box19921_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram17_run0.bind (run row19921Orientation.signs 25 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b1))).map Grid.toRows)
private def box19921_12_gram17_run32 : Option (Grid 12) := box19921_12_gram17_run32Rows.map Grid.ofRows
private theorem box19921_12_gram17_run32_eq : (box19921_12_gram17_run0.bind (run row19921Orientation.signs 25 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b1)) = box19921_12_gram17_run32 := by decide +kernel

private theorem box19921_12_gram17_run : box19921_12_gram16_left.bind (run row19921Orientation.signs 57 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b163b153b142b1b4a1547121303210a3b7b3a761a4a5b3a1b371b3b253215353b164b063b021303210a3b7b3a7b4a163a8a3b7a8b3a1b32153605253b150b1b031) = box19921_12_gram17_run32 :=
  run_from_eq row19921Orientation.signs 32 25 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b163b153b142b1b4a1547121303210a3b7b3a761a4a5b3a1b371b3b253215353b164b063b021303210a3b7b3a7b4a163a8a3b7a8b3a1b32153605253b150b1b031 box19921_12_gram17_run0_eq (box19921_12_gram17_run32_eq)

def box19921_12_gram17 : Tree 12 := .close 57 0xa342423143212130321042a621a4a1b3a263a25343a263b1423121303210b3a721a442a643a561a4a5b3a1b3a263a25354b163b153b142b1b4a1547121303210a3b7b3a761a4a5b3a1b371b3b253215353b164b063b021303210a3b7b3a7b4a163a8a3b7a8b3a1b32153605253b150b1b031
private theorem box19921_12_gram17_checked : box19921_12_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram17_run (by decide +kernel)

private def box19921_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram16_right.bind (run row19921Orientation.signs 21 0x615260b12130321061a465b2615264b0b48021303210a1b3605250b163a8a3b7a1b521b5a5b3b073b253))).map Grid.toRows)
private def box19921_12_gram18_run0 : Option (Grid 12) := box19921_12_gram18_run0Rows.map Grid.ofRows
private theorem box19921_12_gram18_run0_eq : (box19921_12_gram16_right.bind (run row19921Orientation.signs 21 0x615260b12130321061a465b2615264b0b48021303210a1b3605250b163a8a3b7a1b521b5a5b3b073b253)) = box19921_12_gram18_run0 := by decide +kernel

private theorem box19921_12_gram18_run : box19921_12_gram16_right.bind (run row19921Orientation.signs 21 0x615260b12130321061a465b2615264b0b48021303210a1b3605250b163a8a3b7a1b521b5a5b3b073b253) = box19921_12_gram18_run0 :=
  box19921_12_gram18_run0_eq

private def box19921_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram18_run0 0 0 1 11 (109600109298412) false).map Grid.toRows)
private def box19921_12_gram18_left : Option (Grid 12) := box19921_12_gram18_leftRows.map Grid.ofRows
private theorem box19921_12_gram18_left_eq : splitChild? row19921Orientation.signs box19921_12_gram18_run0 0 0 1 11 (109600109298412) false = box19921_12_gram18_left := by decide +kernel

private def box19921_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram18_run0 0 0 1 11 (109600109298412) true).map Grid.toRows)
private def box19921_12_gram18_right : Option (Grid 12) := box19921_12_gram18_rightRows.map Grid.ofRows
private theorem box19921_12_gram18_right_eq : splitChild? row19921Orientation.signs box19921_12_gram18_run0 0 0 1 11 (109600109298412) true = box19921_12_gram18_right := by decide +kernel

private def box19921_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram18_left.bind (run row19921Orientation.signs 32 0x21306320321064b160b121b561a4b25361b264b1b2512130321021b561a4b25361b264b1b4802130321021b58073b25361b263b021303210a1b7a1b521b5b05161b0))).map Grid.toRows)
private def box19921_12_gram19_run0 : Option (Grid 12) := box19921_12_gram19_run0Rows.map Grid.ofRows
private theorem box19921_12_gram19_run0_eq : (box19921_12_gram18_left.bind (run row19921Orientation.signs 32 0x21306320321064b160b121b561a4b25361b264b1b2512130321021b561a4b25361b264b1b4802130321021b58073b25361b263b021303210a1b7a1b521b5b05161b0)) = box19921_12_gram19_run0 := by decide +kernel

private def box19921_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram19_run0.bind (run row19921Orientation.signs 1 0x2130))).map Grid.toRows)
private def box19921_12_gram19_run32 : Option (Grid 12) := box19921_12_gram19_run32Rows.map Grid.ofRows
private theorem box19921_12_gram19_run32_eq : (box19921_12_gram19_run0.bind (run row19921Orientation.signs 1 0x2130)) = box19921_12_gram19_run32 := by decide +kernel

private theorem box19921_12_gram19_run : box19921_12_gram18_left.bind (run row19921Orientation.signs 33 0x21306320321064b160b121b561a4b25361b264b1b2512130321021b561a4b25361b264b1b4802130321021b58073b25361b263b021303210a1b7a1b521b5b05161b0) = box19921_12_gram19_run32 :=
  run_from_eq row19921Orientation.signs 32 1 0x21306320321064b160b121b561a4b25361b264b1b2512130321021b561a4b25361b264b1b4802130321021b58073b25361b263b021303210a1b7a1b521b5b05161b0 box19921_12_gram19_run0_eq (box19921_12_gram19_run32_eq)

private def box19921_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram19_run32 0 0 3 11 (-91615642021706) false).map Grid.toRows)
private def box19921_12_gram19_left : Option (Grid 12) := box19921_12_gram19_leftRows.map Grid.ofRows
private theorem box19921_12_gram19_left_eq : splitChild? row19921Orientation.signs box19921_12_gram19_run32 0 0 3 11 (-91615642021706) false = box19921_12_gram19_left := by decide +kernel

private def box19921_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram19_run32 0 0 3 11 (-91615642021706) true).map Grid.toRows)
private def box19921_12_gram19_right : Option (Grid 12) := box19921_12_gram19_rightRows.map Grid.ofRows
private theorem box19921_12_gram19_right_eq : splitChild? row19921Orientation.signs box19921_12_gram19_run32 0 0 3 11 (-91615642021706) true = box19921_12_gram19_right := by decide +kernel

private def box19921_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram19_left.bind (run row19921Orientation.signs 32 0xa4323241423143212130321043ba42a621a4a263b42121306320321042a6a263a25360b1b4a1427121306320321021b561a472b3a1b3b253725364b160b1b4a121303210a3b7a1b521b561a4a5b3a1b371b3b073b25353b1))).map Grid.toRows)
private def box19921_12_gram20_run0 : Option (Grid 12) := box19921_12_gram20_run0Rows.map Grid.ofRows
private theorem box19921_12_gram20_run0_eq : (box19921_12_gram19_left.bind (run row19921Orientation.signs 32 0xa4323241423143212130321043ba42a621a4a263b42121306320321042a6a263a25360b1b4a1427121306320321021b561a472b3a1b3b253725364b160b1b4a121303210a3b7a1b521b561a4a5b3a1b371b3b073b25353b1)) = box19921_12_gram20_run0 := by decide +kernel

private def box19921_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram20_run0.bind (run row19921Orientation.signs 12 0xa4323241423143212130321043ba42a621a4a263b4212130))).map Grid.toRows)
private def box19921_12_gram20_run32 : Option (Grid 12) := box19921_12_gram20_run32Rows.map Grid.ofRows
private theorem box19921_12_gram20_run32_eq : (box19921_12_gram20_run0.bind (run row19921Orientation.signs 12 0xa4323241423143212130321043ba42a621a4a263b4212130)) = box19921_12_gram20_run32 := by decide +kernel

private theorem box19921_12_gram20_run : box19921_12_gram19_left.bind (run row19921Orientation.signs 44 0xa4323241423143212130321043ba42a621a4a263b42121306320321042a6a263a25360b1b4a1427121306320321021b561a472b3a1b3b253725364b160b1b4a121303210a3b7a1b521b561a4a5b3a1b371b3b073b25353b1) = box19921_12_gram20_run32 :=
  run_from_eq row19921Orientation.signs 32 12 0xa4323241423143212130321043ba42a621a4a263b42121306320321042a6a263a25360b1b4a1427121306320321021b561a472b3a1b3b253725364b160b1b4a121303210a3b7a1b521b561a4a5b3a1b371b3b073b25353b1 box19921_12_gram20_run0_eq (box19921_12_gram20_run32_eq)

def box19921_12_gram20 : Tree 12 := .close 44 0xa4323241423143212130321043ba42a621a4a263b42121306320321042a6a263a25360b1b4a1427121306320321021b561a472b3a1b3b253725364b160b1b4a121303210a3b7a1b521b561a4a5b3a1b371b3b073b25353b1
private theorem box19921_12_gram20_checked : box19921_12_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram20_run (by decide +kernel)

private def box19921_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram19_right.bind (run row19921Orientation.signs 24 0xa543543243212130321043a742a621b543a5a5b3a263b253a25364b1b4a1547121303210a3b7a1b521b5a5b375b3b253))).map Grid.toRows)
private def box19921_12_gram21_run0 : Option (Grid 12) := box19921_12_gram21_run0Rows.map Grid.ofRows
private theorem box19921_12_gram21_run0_eq : (box19921_12_gram19_right.bind (run row19921Orientation.signs 24 0xa543543243212130321043a742a621b543a5a5b3a263b253a25364b1b4a1547121303210a3b7a1b521b5a5b375b3b253)) = box19921_12_gram21_run0 := by decide +kernel

private theorem box19921_12_gram21_run : box19921_12_gram19_right.bind (run row19921Orientation.signs 24 0xa543543243212130321043a742a621b543a5a5b3a263b253a25364b1b4a1547121303210a3b7a1b521b5a5b375b3b253) = box19921_12_gram21_run0 :=
  box19921_12_gram21_run0_eq

def box19921_12_gram21 : Tree 12 := .close 24 0xa543543243212130321043a742a621b543a5a5b3a263b253a25364b1b4a1547121303210a3b7a1b521b5a5b375b3b253
private theorem box19921_12_gram21_checked : box19921_12_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram21_run (by decide +kernel)

def box19921_12_gram19 : Tree 12 := .split 33 0x21306320321064b160b121b561a4b25361b264b1b2512130321021b561a4b25361b264b1b4802130321021b58073b25361b263b021303210a1b7a1b521b5b05161b0 3 11 (-91615642021706) box19921_12_gram20 box19921_12_gram21
private theorem box19921_12_gram19_checked : box19921_12_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram19_run box19921_12_gram19_left_eq box19921_12_gram19_right_eq box19921_12_gram20_checked box19921_12_gram21_checked

private def box19921_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram18_right.bind (run row19921Orientation.signs 23 0x64b161a464b161b2b480213061a48073b25364b061b0b4803210a1b521b5a5b3a1b3b253605253b160b150b1b051))).map Grid.toRows)
private def box19921_12_gram22_run0 : Option (Grid 12) := box19921_12_gram22_run0Rows.map Grid.ofRows
private theorem box19921_12_gram22_run0_eq : (box19921_12_gram18_right.bind (run row19921Orientation.signs 23 0x64b161a464b161b2b480213061a48073b25364b061b0b4803210a1b521b5a5b3a1b3b253605253b160b150b1b051)) = box19921_12_gram22_run0 := by decide +kernel

private theorem box19921_12_gram22_run : box19921_12_gram18_right.bind (run row19921Orientation.signs 23 0x64b161a464b161b2b480213061a48073b25364b061b0b4803210a1b521b5a5b3a1b3b253605253b160b150b1b051) = box19921_12_gram22_run0 :=
  box19921_12_gram22_run0_eq

private def box19921_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram22_run0 0 0 3 11 (-91615642021706) false).map Grid.toRows)
private def box19921_12_gram22_left : Option (Grid 12) := box19921_12_gram22_leftRows.map Grid.ofRows
private theorem box19921_12_gram22_left_eq : splitChild? row19921Orientation.signs box19921_12_gram22_run0 0 0 3 11 (-91615642021706) false = box19921_12_gram22_left := by decide +kernel

private def box19921_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_12_gram22_run0 0 0 3 11 (-91615642021706) true).map Grid.toRows)
private def box19921_12_gram22_right : Option (Grid 12) := box19921_12_gram22_rightRows.map Grid.ofRows
private theorem box19921_12_gram22_right_eq : splitChild? row19921Orientation.signs box19921_12_gram22_run0 0 0 3 11 (-91615642021706) true = box19921_12_gram22_right := by decide +kernel

private def box19921_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram22_left.bind (run row19921Orientation.signs 18 0x504254b142b140b1b4a1b4212130b420321042a6a1b3a263b253a25363b153b150b1b031))).map Grid.toRows)
private def box19921_12_gram23_run0 : Option (Grid 12) := box19921_12_gram23_run0Rows.map Grid.ofRows
private theorem box19921_12_gram23_run0_eq : (box19921_12_gram22_left.bind (run row19921Orientation.signs 18 0x504254b142b140b1b4a1b4212130b420321042a6a1b3a263b253a25363b153b150b1b031)) = box19921_12_gram23_run0 := by decide +kernel

private theorem box19921_12_gram23_run : box19921_12_gram22_left.bind (run row19921Orientation.signs 18 0x504254b142b140b1b4a1b4212130b420321042a6a1b3a263b253a25363b153b150b1b031) = box19921_12_gram23_run0 :=
  box19921_12_gram23_run0_eq

def box19921_12_gram23 : Tree 12 := .close 18 0x504254b142b140b1b4a1b4212130b420321042a6a1b3a263b253a25363b153b150b1b031
private theorem box19921_12_gram23_checked : box19921_12_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box19921_12_gram23_run (by decide +kernel)

private def box19921_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram22_right.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a4a2634231b42164b021306320321042a621b543a5a263b253a25354b163b160b1b4a161a4a5b3a1b33210a3b7a1b521b5a5b3b073b25353b163b0))).map Grid.toRows)
private def box19921_12_gram24_run0 : Option (Grid 12) := box19921_12_gram24_run0Rows.map Grid.ofRows
private theorem box19921_12_gram24_run0_eq : (box19921_12_gram22_right.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a4a2634231b42164b021306320321042a621b543a5a263b253a25354b163b160b1b4a161a4a5b3a1b33210a3b7a1b521b5a5b3b073b25353b163b0)) = box19921_12_gram24_run0 := by decide +kernel

private def box19921_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_12_gram24_run0.bind (run row19921Orientation.signs 3 0x432121303210))).map Grid.toRows)
private def box19921_12_gram24_run32 : Option (Grid 12) := box19921_12_gram24_run32Rows.map Grid.ofRows
private theorem box19921_12_gram24_run32_eq : (box19921_12_gram24_run0.bind (run row19921Orientation.signs 3 0x432121303210)) = box19921_12_gram24_run32 := by decide +kernel

private theorem box19921_12_gram24_run : box19921_12_gram22_right.bind (run row19921Orientation.signs 35 0x43212130321043ba42a621a4a2634231b42164b021306320321042a621b543a5a263b253a25354b163b160b1b4a161a4a5b3a1b33210a3b7a1b521b5a5b3b073b25353b163b0) = box19921_12_gram24_run32 :=
  run_from_eq row19921Orientation.signs 32 3 0x43212130321043ba42a621a4a2634231b42164b021306320321042a621b543a5a263b253a25354b163b160b1b4a161a4a5b3a1b33210a3b7a1b521b5a5b3b073b25353b163b0 box19921_12_gram24_run0_eq (box19921_12_gram24_run32_eq)

def box19921_12_gram24 : Tree 12 := .close 35 0x43212130321043ba42a621a4a2634231b42164b021306320321042a621b543a5a263b253a25354b163b160b1b4a161a4a5b3a1b33210a3b7a1b521b5a5b3b073b25353b163b0
private theorem box19921_12_gram24_checked : box19921_12_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box19921_12_gram24_run (by decide +kernel)

def box19921_12_gram22 : Tree 12 := .split 23 0x64b161a464b161b2b480213061a48073b25364b061b0b4803210a1b521b5a5b3a1b3b253605253b160b150b1b051 3 11 (-91615642021706) box19921_12_gram23 box19921_12_gram24
private theorem box19921_12_gram22_checked : box19921_12_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram22_run box19921_12_gram22_left_eq box19921_12_gram22_right_eq box19921_12_gram23_checked box19921_12_gram24_checked

def box19921_12_gram18 : Tree 12 := .split 21 0x615260b12130321061a465b2615264b0b48021303210a1b3605250b163a8a3b7a1b521b5a5b3b073b253 1 11 (109600109298412) box19921_12_gram19 box19921_12_gram22
private theorem box19921_12_gram18_checked : box19921_12_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram18_run box19921_12_gram18_left_eq box19921_12_gram18_right_eq box19921_12_gram19_checked box19921_12_gram22_checked

def box19921_12_gram16 : Tree 12 := .split 4 0x70b3b07370b8b051 3 11 (-96276351259205) box19921_12_gram17 box19921_12_gram18
private theorem box19921_12_gram16_checked : box19921_12_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram16_run box19921_12_gram16_left_eq box19921_12_gram16_right_eq box19921_12_gram17_checked box19921_12_gram18_checked

def box19921_12_gram8 : Tree 12 := .split 0 0x0 1 11 (104065979444148) box19921_12_gram9 box19921_12_gram16
private theorem box19921_12_gram8_checked : box19921_12_gram8.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box19921_12_gram8_run box19921_12_gram8_left_eq box19921_12_gram8_right_eq box19921_12_gram9_checked box19921_12_gram16_checked

def box19921_12_gram4 : Tree 12 := .split 13 0x87b3a5b3b3a7a3b7b3a7a3b7b3a7a3b7b3a7a3b7b3a772a3a3b7 1 11 (92997719735621) box19921_12_gram5 box19921_12_gram8
theorem box19921_12_gram4_checked : box19921_12_gram4.checkToFrom row19921Orientation.signs (fun _ => false) box19921_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box19921_12_gram4_run box19921_12_gram4_left_eq box19921_12_gram4_right_eq box19921_12_gram5_checked box19921_12_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
