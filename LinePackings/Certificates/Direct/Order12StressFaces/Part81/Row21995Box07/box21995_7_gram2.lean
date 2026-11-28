module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box07.Bounds

/-! # Gram checks for row 21995 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box21995_7_gram2_run : box21995_7_gram1_left.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram1_left :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram1_left

private def box21995_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram1_left 0 0 0 5 (163724394007018) false).map Grid.toRows)
private def box21995_7_gram2_left : Option (Grid 12) := box21995_7_gram2_leftRows.map Grid.ofRows
private theorem box21995_7_gram2_left_eq : splitChild? row21995Orientation.signs box21995_7_gram1_left 0 0 0 5 (163724394007018) false = box21995_7_gram2_left := by decide +kernel

private def box21995_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram1_left 0 0 0 5 (163724394007018) true).map Grid.toRows)
private def box21995_7_gram2_right : Option (Grid 12) := box21995_7_gram2_rightRows.map Grid.ofRows
private theorem box21995_7_gram2_right_eq : splitChild? row21995Orientation.signs box21995_7_gram1_left 0 0 0 5 (163724394007018) true = box21995_7_gram2_right := by decide +kernel

private def box21995_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram2_left.bind (run row21995Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150))).map Grid.toRows)
private def box21995_7_gram3_run0 : Option (Grid 12) := box21995_7_gram3_run0Rows.map Grid.ofRows
private theorem box21995_7_gram3_run0_eq : (box21995_7_gram2_left.bind (run row21995Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150)) = box21995_7_gram3_run0 := by decide +kernel

private theorem box21995_7_gram3_run : box21995_7_gram2_left.bind (run row21995Orientation.signs 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150) = box21995_7_gram3_run0 :=
  box21995_7_gram3_run0_eq

def box21995_7_gram3 : Tree 12 := .close 24 0x503150212150213053203210215332515321502121502130532032105021215021303210502121502130321050212150
private theorem box21995_7_gram3_checked : box21995_7_gram3.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram3_run (by decide +kernel)

private theorem box21995_7_gram4_run : box21995_7_gram2_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram2_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram2_right

private def box21995_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram2_right 0 0 1 11 (44346197587929) false).map Grid.toRows)
private def box21995_7_gram4_left : Option (Grid 12) := box21995_7_gram4_leftRows.map Grid.ofRows
private theorem box21995_7_gram4_left_eq : splitChild? row21995Orientation.signs box21995_7_gram2_right 0 0 1 11 (44346197587929) false = box21995_7_gram4_left := by decide +kernel

private def box21995_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram2_right 0 0 1 11 (44346197587929) true).map Grid.toRows)
private def box21995_7_gram4_right : Option (Grid 12) := box21995_7_gram4_rightRows.map Grid.ofRows
private theorem box21995_7_gram4_right_eq : splitChild? row21995Orientation.signs box21995_7_gram2_right 0 0 1 11 (44346197587929) true = box21995_7_gram4_right := by decide +kernel

private def box21995_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram4_left.bind (run row21995Orientation.signs 17 0xa2b5a1b4a5b1b4a1a3b8a1b4a8b1b4a1a1b4b4a1a1b8a8b7a1b554b1b781b751b251))).map Grid.toRows)
private def box21995_7_gram5_run0 : Option (Grid 12) := box21995_7_gram5_run0Rows.map Grid.ofRows
private theorem box21995_7_gram5_run0_eq : (box21995_7_gram4_left.bind (run row21995Orientation.signs 17 0xa2b5a1b4a5b1b4a1a3b8a1b4a8b1b4a1a1b4b4a1a1b8a8b7a1b554b1b781b751b251)) = box21995_7_gram5_run0 := by decide +kernel

private theorem box21995_7_gram5_run : box21995_7_gram4_left.bind (run row21995Orientation.signs 17 0xa2b5a1b4a5b1b4a1a3b8a1b4a8b1b4a1a1b4b4a1a1b8a8b7a1b554b1b781b751b251) = box21995_7_gram5_run0 :=
  box21995_7_gram5_run0_eq

private def box21995_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram5_run0 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box21995_7_gram5_left : Option (Grid 12) := box21995_7_gram5_leftRows.map Grid.ofRows
private theorem box21995_7_gram5_left_eq : splitChild? row21995Orientation.signs box21995_7_gram5_run0 0 0 0 5 (185233882200497) false = box21995_7_gram5_left := by decide +kernel

private def box21995_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram5_run0 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box21995_7_gram5_right : Option (Grid 12) := box21995_7_gram5_rightRows.map Grid.ofRows
private theorem box21995_7_gram5_right_eq : splitChild? row21995Orientation.signs box21995_7_gram5_run0 0 0 0 5 (185233882200497) true = box21995_7_gram5_right := by decide +kernel

private def box21995_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram5_left.bind (run row21995Orientation.signs 32 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4a094b052b251a051405194a0a6909460213054203210a1b5b2838253b352a532b251a0514051a321213054203210b2858253a532b0514051a321325021505310))).map Grid.toRows)
private def box21995_7_gram6_run0 : Option (Grid 12) := box21995_7_gram6_run0Rows.map Grid.ofRows
private theorem box21995_7_gram6_run0_eq : (box21995_7_gram5_left.bind (run row21995Orientation.signs 32 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4a094b052b251a051405194a0a6909460213054203210a1b5b2838253b352a532b251a0514051a321213054203210b2858253a532b0514051a321325021505310)) = box21995_7_gram6_run0 := by decide +kernel

private def box21995_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram6_run0.bind (run row21995Orientation.signs 18 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4))).map Grid.toRows)
private def box21995_7_gram6_run32 : Option (Grid 12) := box21995_7_gram6_run32Rows.map Grid.ofRows
private theorem box21995_7_gram6_run32_eq : (box21995_7_gram6_run0.bind (run row21995Orientation.signs 18 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4)) = box21995_7_gram6_run32 := by decide +kernel

private theorem box21995_7_gram6_run : box21995_7_gram5_left.bind (run row21995Orientation.signs 50 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4a094b052b251a051405194a0a6909460213054203210a1b5b2838253b352a532b251a0514051a321213054203210b2858253a532b0514051a321325021505310) = box21995_7_gram6_run32 :=
  run_from_eq row21995Orientation.signs 32 18 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4a094b052b251a051405194a0a6909460213054203210a1b5b2838253b352a532b251a0514051a321213054203210b2858253a532b0514051a321325021505310 box21995_7_gram6_run0_eq (box21995_7_gram6_run32_eq)

def box21995_7_gram6 : Tree 12 := .close 50 0xb052b2a1b261a261b061a64161b0b6902130b610321061a4a164b06161b0b690a69061a4a094b052b251a051405194a0a6909460213054203210a1b5b2838253b352a532b251a0514051a321213054203210b2858253a532b0514051a321325021505310
private theorem box21995_7_gram6_checked : box21995_7_gram6.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram6_run (by decide +kernel)

private def box21995_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram5_right.bind (run row21995Orientation.signs 32 0xa1b5a532a3213210a2b5a1b52153a532a5b1a321a2b5a1b5a532a5b1b251a3213210a2b5a1b52153a532b251a3213210a2b5a1b52153a532b251a3213210215321505310))).map Grid.toRows)
private def box21995_7_gram7_run0 : Option (Grid 12) := box21995_7_gram7_run0Rows.map Grid.ofRows
private theorem box21995_7_gram7_run0_eq : (box21995_7_gram5_right.bind (run row21995Orientation.signs 32 0xa1b5a532a3213210a2b5a1b52153a532a5b1a321a2b5a1b5a532a5b1b251a3213210a2b5a1b52153a532b251a3213210a2b5a1b52153a532b251a3213210215321505310)) = box21995_7_gram7_run0 := by decide +kernel

private def box21995_7_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram7_run0.bind (run row21995Orientation.signs 2 0xa1b5a532))).map Grid.toRows)
private def box21995_7_gram7_run32 : Option (Grid 12) := box21995_7_gram7_run32Rows.map Grid.ofRows
private theorem box21995_7_gram7_run32_eq : (box21995_7_gram7_run0.bind (run row21995Orientation.signs 2 0xa1b5a532)) = box21995_7_gram7_run32 := by decide +kernel

private theorem box21995_7_gram7_run : box21995_7_gram5_right.bind (run row21995Orientation.signs 34 0xa1b5a532a3213210a2b5a1b52153a532a5b1a321a2b5a1b5a532a5b1b251a3213210a2b5a1b52153a532b251a3213210a2b5a1b52153a532b251a3213210215321505310) = box21995_7_gram7_run32 :=
  run_from_eq row21995Orientation.signs 32 2 0xa1b5a532a3213210a2b5a1b52153a532a5b1a321a2b5a1b5a532a5b1b251a3213210a2b5a1b52153a532b251a3213210a2b5a1b52153a532b251a3213210215321505310 box21995_7_gram7_run0_eq (box21995_7_gram7_run32_eq)

private def box21995_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram7_run32 0 0 1 11 (32746399530354) false).map Grid.toRows)
private def box21995_7_gram7_left : Option (Grid 12) := box21995_7_gram7_leftRows.map Grid.ofRows
private theorem box21995_7_gram7_left_eq : splitChild? row21995Orientation.signs box21995_7_gram7_run32 0 0 1 11 (32746399530354) false = box21995_7_gram7_left := by decide +kernel

private def box21995_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram7_run32 0 0 1 11 (32746399530354) true).map Grid.toRows)
private def box21995_7_gram7_right : Option (Grid 12) := box21995_7_gram7_rightRows.map Grid.ofRows
private theorem box21995_7_gram7_right_eq : splitChild? row21995Orientation.signs box21995_7_gram7_run32 0 0 1 11 (32746399530354) true = box21995_7_gram7_right := by decide +kernel

private def box21995_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251))).map Grid.toRows)
private def box21995_7_gram8_run0 : Option (Grid 12) := box21995_7_gram8_run0Rows.map Grid.ofRows
private theorem box21995_7_gram8_run0_eq : (box21995_7_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251)) = box21995_7_gram8_run0 := by decide +kernel

private theorem box21995_7_gram8_run : box21995_7_gram7_left.bind (run row21995Orientation.signs 3 0xb5a2a5b1b251) = box21995_7_gram8_run0 :=
  box21995_7_gram8_run0_eq

def box21995_7_gram8 : Tree 12 := .close 3 0xb5a2a5b1b251
private theorem box21995_7_gram8_checked : box21995_7_gram8.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram8_run (by decide +kernel)

private def box21995_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram7_right.bind (run row21995Orientation.signs 20 0xa09690a4a094a064a0b140b1b4a194a0a6909460a640a1b8a1b5a532a0b140b1b4a1b051a051a321))).map Grid.toRows)
private def box21995_7_gram9_run0 : Option (Grid 12) := box21995_7_gram9_run0Rows.map Grid.ofRows
private theorem box21995_7_gram9_run0_eq : (box21995_7_gram7_right.bind (run row21995Orientation.signs 20 0xa09690a4a094a064a0b140b1b4a194a0a6909460a640a1b8a1b5a532a0b140b1b4a1b051a051a321)) = box21995_7_gram9_run0 := by decide +kernel

private theorem box21995_7_gram9_run : box21995_7_gram7_right.bind (run row21995Orientation.signs 20 0xa09690a4a094a064a0b140b1b4a194a0a6909460a640a1b8a1b5a532a0b140b1b4a1b051a051a321) = box21995_7_gram9_run0 :=
  box21995_7_gram9_run0_eq

def box21995_7_gram9 : Tree 12 := .close 20 0xa09690a4a094a064a0b140b1b4a194a0a6909460a640a1b8a1b5a532a0b140b1b4a1b051a051a321
private theorem box21995_7_gram9_checked : box21995_7_gram9.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram7_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram9_run (by decide +kernel)

def box21995_7_gram7 : Tree 12 := .split 34 0xa1b5a532a3213210a2b5a1b52153a532a5b1a321a2b5a1b5a532a5b1b251a3213210a2b5a1b52153a532b251a3213210a2b5a1b52153a532b251a3213210215321505310 1 11 (32746399530354) box21995_7_gram8 box21995_7_gram9
private theorem box21995_7_gram7_checked : box21995_7_gram7.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram5_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram7_run box21995_7_gram7_left_eq box21995_7_gram7_right_eq box21995_7_gram8_checked box21995_7_gram9_checked

def box21995_7_gram5 : Tree 12 := .split 17 0xa2b5a1b4a5b1b4a1a3b8a1b4a8b1b4a1a1b4b4a1a1b8a8b7a1b554b1b781b751b251 0 5 (185233882200497) box21995_7_gram6 box21995_7_gram7
private theorem box21995_7_gram5_checked : box21995_7_gram5.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram5_run box21995_7_gram5_left_eq box21995_7_gram5_right_eq box21995_7_gram6_checked box21995_7_gram7_checked

private theorem box21995_7_gram10_run : box21995_7_gram4_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram4_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram4_right

private def box21995_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram4_right 0 0 0 5 (185233882200497) false).map Grid.toRows)
private def box21995_7_gram10_left : Option (Grid 12) := box21995_7_gram10_leftRows.map Grid.ofRows
private theorem box21995_7_gram10_left_eq : splitChild? row21995Orientation.signs box21995_7_gram4_right 0 0 0 5 (185233882200497) false = box21995_7_gram10_left := by decide +kernel

private def box21995_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram4_right 0 0 0 5 (185233882200497) true).map Grid.toRows)
private def box21995_7_gram10_right : Option (Grid 12) := box21995_7_gram10_rightRows.map Grid.ofRows
private theorem box21995_7_gram10_right_eq : splitChild? row21995Orientation.signs box21995_7_gram4_right 0 0 0 5 (185233882200497) true = box21995_7_gram10_right := by decide +kernel

private def box21995_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram10_left.bind (run row21995Orientation.signs 11 0x7153b751b4907120738570537032b051325021505310))).map Grid.toRows)
private def box21995_7_gram11_run0 : Option (Grid 12) := box21995_7_gram11_run0Rows.map Grid.ofRows
private theorem box21995_7_gram11_run0_eq : (box21995_7_gram10_left.bind (run row21995Orientation.signs 11 0x7153b751b4907120738570537032b051325021505310)) = box21995_7_gram11_run0 := by decide +kernel

private theorem box21995_7_gram11_run : box21995_7_gram10_left.bind (run row21995Orientation.signs 11 0x7153b751b4907120738570537032b051325021505310) = box21995_7_gram11_run0 :=
  box21995_7_gram11_run0_eq

private def box21995_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram11_run0 0 0 1 11 (55945995645504) false).map Grid.toRows)
private def box21995_7_gram11_left : Option (Grid 12) := box21995_7_gram11_leftRows.map Grid.ofRows
private theorem box21995_7_gram11_left_eq : splitChild? row21995Orientation.signs box21995_7_gram11_run0 0 0 1 11 (55945995645504) false = box21995_7_gram11_left := by decide +kernel

private def box21995_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram11_run0 0 0 1 11 (55945995645504) true).map Grid.toRows)
private def box21995_7_gram11_right : Option (Grid 12) := box21995_7_gram11_rightRows.map Grid.ofRows
private theorem box21995_7_gram11_right_eq : splitChild? row21995Orientation.signs box21995_7_gram11_run0 0 0 1 11 (55945995645504) true = box21995_7_gram11_right := by decide +kernel

private def box21995_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram11_left.bind (run row21995Orientation.signs 26 0xb06440b1b4818451b051b49084ba8475b1a474b154b140b1b4a1b4909460a1b4b4a14051b690b490a1b8a8b7a1b454b1b781b051))).map Grid.toRows)
private def box21995_7_gram12_run0 : Option (Grid 12) := box21995_7_gram12_run0Rows.map Grid.ofRows
private theorem box21995_7_gram12_run0_eq : (box21995_7_gram11_left.bind (run row21995Orientation.signs 26 0xb06440b1b4818451b051b49084ba8475b1a474b154b140b1b4a1b4909460a1b4b4a14051b690b490a1b8a8b7a1b454b1b781b051)) = box21995_7_gram12_run0 := by decide +kernel

private theorem box21995_7_gram12_run : box21995_7_gram11_left.bind (run row21995Orientation.signs 26 0xb06440b1b4818451b051b49084ba8475b1a474b154b140b1b4a1b4909460a1b4b4a14051b690b490a1b8a8b7a1b454b1b781b051) = box21995_7_gram12_run0 :=
  box21995_7_gram12_run0_eq

def box21995_7_gram12 : Tree 12 := .close 26 0xb06440b1b4818451b051b49084ba8475b1a474b154b140b1b4a1b4909460a1b4b4a14051b690b490a1b8a8b7a1b454b1b781b051
private theorem box21995_7_gram12_checked : box21995_7_gram12.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram12_run (by decide +kernel)

private def box21995_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram11_right.bind (run row21995Orientation.signs 5 0xb690a1b8a8b7b781b051))).map Grid.toRows)
private def box21995_7_gram13_run0 : Option (Grid 12) := box21995_7_gram13_run0Rows.map Grid.ofRows
private theorem box21995_7_gram13_run0_eq : (box21995_7_gram11_right.bind (run row21995Orientation.signs 5 0xb690a1b8a8b7b781b051)) = box21995_7_gram13_run0 := by decide +kernel

private theorem box21995_7_gram13_run : box21995_7_gram11_right.bind (run row21995Orientation.signs 5 0xb690a1b8a8b7b781b051) = box21995_7_gram13_run0 :=
  box21995_7_gram13_run0_eq

private def box21995_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram13_run0 0 0 0 5 (174479138103757) false).map Grid.toRows)
private def box21995_7_gram13_left : Option (Grid 12) := box21995_7_gram13_leftRows.map Grid.ofRows
private theorem box21995_7_gram13_left_eq : splitChild? row21995Orientation.signs box21995_7_gram13_run0 0 0 0 5 (174479138103757) false = box21995_7_gram13_left := by decide +kernel

private def box21995_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram13_run0 0 0 0 5 (174479138103757) true).map Grid.toRows)
private def box21995_7_gram13_right : Option (Grid 12) := box21995_7_gram13_rightRows.map Grid.ofRows
private theorem box21995_7_gram13_right_eq : splitChild? row21995Orientation.signs box21995_7_gram13_run0 0 0 0 5 (174479138103757) true = box21995_7_gram13_right := by decide +kernel

private def box21995_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram13_left.bind (run row21995Orientation.signs 23 0xb1a4a164a690b460a1b8a8b7b781a0514051542161b0b6902130a0b27132a5b154b1b251b051b460325021505310))).map Grid.toRows)
private def box21995_7_gram14_run0 : Option (Grid 12) := box21995_7_gram14_run0Rows.map Grid.ofRows
private theorem box21995_7_gram14_run0_eq : (box21995_7_gram13_left.bind (run row21995Orientation.signs 23 0xb1a4a164a690b460a1b8a8b7b781a0514051542161b0b6902130a0b27132a5b154b1b251b051b460325021505310)) = box21995_7_gram14_run0 := by decide +kernel

private theorem box21995_7_gram14_run : box21995_7_gram13_left.bind (run row21995Orientation.signs 23 0xb1a4a164a690b460a1b8a8b7b781a0514051542161b0b6902130a0b27132a5b154b1b251b051b460325021505310) = box21995_7_gram14_run0 :=
  box21995_7_gram14_run0_eq

def box21995_7_gram14 : Tree 12 := .close 23 0xb1a4a164a690b460a1b8a8b7b781a0514051542161b0b6902130a0b27132a5b154b1b251b051b460325021505310
private theorem box21995_7_gram14_checked : box21995_7_gram14.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram14_run (by decide +kernel)

private def box21995_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram13_right.bind (run row21995Orientation.signs 27 0xb481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1a1b8a8b761a4a164b781a6b061b0b46071207153a0b2a0b1b251b05121505310))).map Grid.toRows)
private def box21995_7_gram15_run0 : Option (Grid 12) := box21995_7_gram15_run0Rows.map Grid.ofRows
private theorem box21995_7_gram15_run0_eq : (box21995_7_gram13_right.bind (run row21995Orientation.signs 27 0xb481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1a1b8a8b761a4a164b781a6b061b0b46071207153a0b2a0b1b251b05121505310)) = box21995_7_gram15_run0 := by decide +kernel

private theorem box21995_7_gram15_run : box21995_7_gram13_right.bind (run row21995Orientation.signs 27 0xb481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1a1b8a8b761a4a164b781a6b061b0b46071207153a0b2a0b1b251b05121505310) = box21995_7_gram15_run0 :=
  box21995_7_gram15_run0_eq

def box21995_7_gram15 : Tree 12 := .close 27 0xb481b46084ba81ba84a7a164a8b1a6b174b140b1b4a1a1b8a8b761a4a164b781a6b061b0b46071207153a0b2a0b1b251b05121505310
private theorem box21995_7_gram15_checked : box21995_7_gram15.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram13_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram15_run (by decide +kernel)

def box21995_7_gram13 : Tree 12 := .split 5 0xb690a1b8a8b7b781b051 0 5 (174479138103757) box21995_7_gram14 box21995_7_gram15
private theorem box21995_7_gram13_checked : box21995_7_gram13.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram13_run box21995_7_gram13_left_eq box21995_7_gram13_right_eq box21995_7_gram14_checked box21995_7_gram15_checked

def box21995_7_gram11 : Tree 12 := .split 11 0x7153b751b4907120738570537032b051325021505310 1 11 (55945995645504) box21995_7_gram12 box21995_7_gram13
private theorem box21995_7_gram11_checked : box21995_7_gram11.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram11_run box21995_7_gram11_left_eq box21995_7_gram11_right_eq box21995_7_gram12_checked box21995_7_gram13_checked

private theorem box21995_7_gram16_run : box21995_7_gram10_right.bind (run row21995Orientation.signs 0 0x0) = box21995_7_gram10_right :=
  run_from_zero row21995Orientation.signs 0 box21995_7_gram10_right

private def box21995_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram10_right 0 0 1 11 (55945995645504) false).map Grid.toRows)
private def box21995_7_gram16_left : Option (Grid 12) := box21995_7_gram16_leftRows.map Grid.ofRows
private theorem box21995_7_gram16_left_eq : splitChild? row21995Orientation.signs box21995_7_gram10_right 0 0 1 11 (55945995645504) false = box21995_7_gram16_left := by decide +kernel

private def box21995_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram10_right 0 0 1 11 (55945995645504) true).map Grid.toRows)
private def box21995_7_gram16_right : Option (Grid 12) := box21995_7_gram16_rightRows.map Grid.ofRows
private theorem box21995_7_gram16_right_eq : splitChild? row21995Orientation.signs box21995_7_gram10_right 0 0 1 11 (55945995645504) true = box21995_7_gram16_right := by decide +kernel

private def box21995_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram16_left.bind (run row21995Orientation.signs 32 0xa09690a4a094a06440b1b4a0a6909460a64040b1b4a0a0b140b1b4a1a051a1b8a1b4a8b1a5b1b4a1a1b4b4a1a1b4b4a1b460a1b8a8b7b781b690a1b571b5b751b051))).map Grid.toRows)
private def box21995_7_gram17_run0 : Option (Grid 12) := box21995_7_gram17_run0Rows.map Grid.ofRows
private theorem box21995_7_gram17_run0_eq : (box21995_7_gram16_left.bind (run row21995Orientation.signs 32 0xa09690a4a094a06440b1b4a0a6909460a64040b1b4a0a0b140b1b4a1a051a1b8a1b4a8b1a5b1b4a1a1b4b4a1a1b4b4a1b460a1b8a8b7b781b690a1b571b5b751b051)) = box21995_7_gram17_run0 := by decide +kernel

private def box21995_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram17_run0.bind (run row21995Orientation.signs 1 0xa096))).map Grid.toRows)
private def box21995_7_gram17_run32 : Option (Grid 12) := box21995_7_gram17_run32Rows.map Grid.ofRows
private theorem box21995_7_gram17_run32_eq : (box21995_7_gram17_run0.bind (run row21995Orientation.signs 1 0xa096)) = box21995_7_gram17_run32 := by decide +kernel

private theorem box21995_7_gram17_run : box21995_7_gram16_left.bind (run row21995Orientation.signs 33 0xa09690a4a094a06440b1b4a0a6909460a64040b1b4a0a0b140b1b4a1a051a1b8a1b4a8b1a5b1b4a1a1b4b4a1a1b4b4a1b460a1b8a8b7b781b690a1b571b5b751b051) = box21995_7_gram17_run32 :=
  run_from_eq row21995Orientation.signs 32 1 0xa09690a4a094a06440b1b4a0a6909460a64040b1b4a0a0b140b1b4a1a051a1b8a1b4a8b1a5b1b4a1a1b4b4a1a1b4b4a1b460a1b8a8b7b781b690a1b571b5b751b051 box21995_7_gram17_run0_eq (box21995_7_gram17_run32_eq)

def box21995_7_gram17 : Tree 12 := .close 33 0xa09690a4a094a06440b1b4a0a6909460a64040b1b4a0a0b140b1b4a1a051a1b8a1b4a8b1a5b1b4a1a1b4b4a1a1b4b4a1b460a1b8a8b7b781b690a1b571b5b751b051
private theorem box21995_7_gram17_checked : box21995_7_gram17.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram17_run (by decide +kernel)

private def box21995_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram16_right.bind (run row21995Orientation.signs 3 0xb720b251b051))).map Grid.toRows)
private def box21995_7_gram18_run0 : Option (Grid 12) := box21995_7_gram18_run0Rows.map Grid.ofRows
private theorem box21995_7_gram18_run0_eq : (box21995_7_gram16_right.bind (run row21995Orientation.signs 3 0xb720b251b051)) = box21995_7_gram18_run0 := by decide +kernel

private theorem box21995_7_gram18_run : box21995_7_gram16_right.bind (run row21995Orientation.signs 3 0xb720b251b051) = box21995_7_gram18_run0 :=
  box21995_7_gram18_run0_eq

private def box21995_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram18_run0 0 0 0 5 (195988626297236) false).map Grid.toRows)
private def box21995_7_gram18_left : Option (Grid 12) := box21995_7_gram18_leftRows.map Grid.ofRows
private theorem box21995_7_gram18_left_eq : splitChild? row21995Orientation.signs box21995_7_gram18_run0 0 0 0 5 (195988626297236) false = box21995_7_gram18_left := by decide +kernel

private def box21995_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram18_run0 0 0 0 5 (195988626297236) true).map Grid.toRows)
private def box21995_7_gram18_right : Option (Grid 12) := box21995_7_gram18_rightRows.map Grid.ofRows
private theorem box21995_7_gram18_right_eq : splitChild? row21995Orientation.signs box21995_7_gram18_run0 0 0 0 5 (195988626297236) true = box21995_7_gram18_right := by decide +kernel

private def box21995_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram18_left.bind (run row21995Orientation.signs 32 0xb06440b1b48184baa84284b1a2b142b18451b4a0b46084ba847574b154b140b1b4a0a0b1b4a1a1b8a8b7a164b781a6b0b46082537153a0b161b0b69071203210a1b873857053a8b2a0b27032b251b05121505310))).map Grid.toRows)
private def box21995_7_gram19_run0 : Option (Grid 12) := box21995_7_gram19_run0Rows.map Grid.ofRows
private theorem box21995_7_gram19_run0_eq : (box21995_7_gram18_left.bind (run row21995Orientation.signs 32 0xb06440b1b48184baa84284b1a2b142b18451b4a0b46084ba847574b154b140b1b4a0a0b1b4a1a1b8a8b7a164b781a6b0b46082537153a0b161b0b69071203210a1b873857053a8b2a0b27032b251b05121505310)) = box21995_7_gram19_run0 := by decide +kernel

private def box21995_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram19_run0.bind (run row21995Orientation.signs 10 0xb06440b1b48184baa84284b1a2b142b18451b4a0))).map Grid.toRows)
private def box21995_7_gram19_run32 : Option (Grid 12) := box21995_7_gram19_run32Rows.map Grid.ofRows
private theorem box21995_7_gram19_run32_eq : (box21995_7_gram19_run0.bind (run row21995Orientation.signs 10 0xb06440b1b48184baa84284b1a2b142b18451b4a0)) = box21995_7_gram19_run32 := by decide +kernel

private theorem box21995_7_gram19_run : box21995_7_gram18_left.bind (run row21995Orientation.signs 42 0xb06440b1b48184baa84284b1a2b142b18451b4a0b46084ba847574b154b140b1b4a0a0b1b4a1a1b8a8b7a164b781a6b0b46082537153a0b161b0b69071203210a1b873857053a8b2a0b27032b251b05121505310) = box21995_7_gram19_run32 :=
  run_from_eq row21995Orientation.signs 32 10 0xb06440b1b48184baa84284b1a2b142b18451b4a0b46084ba847574b154b140b1b4a0a0b1b4a1a1b8a8b7a164b781a6b0b46082537153a0b161b0b69071203210a1b873857053a8b2a0b27032b251b05121505310 box21995_7_gram19_run0_eq (box21995_7_gram19_run32_eq)

def box21995_7_gram19 : Tree 12 := .close 42 0xb06440b1b48184baa84284b1a2b142b18451b4a0b46084ba847574b154b140b1b4a0a0b1b4a1a1b8a8b7a164b781a6b0b46082537153a0b161b0b69071203210a1b873857053a8b2a0b27032b251b05121505310
private theorem box21995_7_gram19_checked : box21995_7_gram19.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram19_run (by decide +kernel)

private def box21995_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram18_right.bind (run row21995Orientation.signs 10 0xa1b82153a8b2b460b690b251b051325021505310))).map Grid.toRows)
private def box21995_7_gram20_run0 : Option (Grid 12) := box21995_7_gram20_run0Rows.map Grid.ofRows
private theorem box21995_7_gram20_run0_eq : (box21995_7_gram18_right.bind (run row21995Orientation.signs 10 0xa1b82153a8b2b460b690b251b051325021505310)) = box21995_7_gram20_run0 := by decide +kernel

private theorem box21995_7_gram20_run : box21995_7_gram18_right.bind (run row21995Orientation.signs 10 0xa1b82153a8b2b460b690b251b051325021505310) = box21995_7_gram20_run0 :=
  box21995_7_gram20_run0_eq

private def box21995_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram20_run0 0 0 1 11 (61745894674291) false).map Grid.toRows)
private def box21995_7_gram20_left : Option (Grid 12) := box21995_7_gram20_leftRows.map Grid.ofRows
private theorem box21995_7_gram20_left_eq : splitChild? row21995Orientation.signs box21995_7_gram20_run0 0 0 1 11 (61745894674291) false = box21995_7_gram20_left := by decide +kernel

private def box21995_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_7_gram20_run0 0 0 1 11 (61745894674291) true).map Grid.toRows)
private def box21995_7_gram20_right : Option (Grid 12) := box21995_7_gram20_rightRows.map Grid.ofRows
private theorem box21995_7_gram20_right_eq : splitChild? row21995Orientation.signs box21995_7_gram20_run0 0 0 1 11 (61745894674291) true = box21995_7_gram20_right := by decide +kernel

private def box21995_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram20_left.bind (run row21995Orientation.signs 20 0xba41b4a0b460a1b8a164a8b1a0b140b1a6b061b0b4a0b690b460a1b8a1b4a8b2a0b2a0b1b251b051))).map Grid.toRows)
private def box21995_7_gram21_run0 : Option (Grid 12) := box21995_7_gram21_run0Rows.map Grid.ofRows
private theorem box21995_7_gram21_run0_eq : (box21995_7_gram20_left.bind (run row21995Orientation.signs 20 0xba41b4a0b460a1b8a164a8b1a0b140b1a6b061b0b4a0b690b460a1b8a1b4a8b2a0b2a0b1b251b051)) = box21995_7_gram21_run0 := by decide +kernel

private theorem box21995_7_gram21_run : box21995_7_gram20_left.bind (run row21995Orientation.signs 20 0xba41b4a0b460a1b8a164a8b1a0b140b1a6b061b0b4a0b690b460a1b8a1b4a8b2a0b2a0b1b251b051) = box21995_7_gram21_run0 :=
  box21995_7_gram21_run0_eq

def box21995_7_gram21 : Tree 12 := .close 20 0xba41b4a0b460a1b8a164a8b1a0b140b1a6b061b0b4a0b690b460a1b8a1b4a8b2a0b2a0b1b251b051
private theorem box21995_7_gram21_checked : box21995_7_gram21.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box21995_7_gram21_run (by decide +kernel)

private def box21995_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_7_gram20_right.bind (run row21995Orientation.signs 21 0xba41b4a0b460a1b8a164a8b140b1b4a1a6b0b460a164a0b1a6b061b0b690a1b8a8b2a0b2a0b1b251b051))).map Grid.toRows)
private def box21995_7_gram22_run0 : Option (Grid 12) := box21995_7_gram22_run0Rows.map Grid.ofRows
private theorem box21995_7_gram22_run0_eq : (box21995_7_gram20_right.bind (run row21995Orientation.signs 21 0xba41b4a0b460a1b8a164a8b140b1b4a1a6b0b460a164a0b1a6b061b0b690a1b8a8b2a0b2a0b1b251b051)) = box21995_7_gram22_run0 := by decide +kernel

private theorem box21995_7_gram22_run : box21995_7_gram20_right.bind (run row21995Orientation.signs 21 0xba41b4a0b460a1b8a164a8b140b1b4a1a6b0b460a164a0b1a6b061b0b690a1b8a8b2a0b2a0b1b251b051) = box21995_7_gram22_run0 :=
  box21995_7_gram22_run0_eq

def box21995_7_gram22 : Tree 12 := .close 21 0xba41b4a0b460a1b8a164a8b140b1b4a1a6b0b460a164a0b1a6b061b0b690a1b8a8b2a0b2a0b1b251b051
private theorem box21995_7_gram22_checked : box21995_7_gram22.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box21995_7_gram22_run (by decide +kernel)

def box21995_7_gram20 : Tree 12 := .split 10 0xa1b82153a8b2b460b690b251b051325021505310 1 11 (61745894674291) box21995_7_gram21 box21995_7_gram22
private theorem box21995_7_gram20_checked : box21995_7_gram20.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram20_run box21995_7_gram20_left_eq box21995_7_gram20_right_eq box21995_7_gram21_checked box21995_7_gram22_checked

def box21995_7_gram18 : Tree 12 := .split 3 0xb720b251b051 0 5 (195988626297236) box21995_7_gram19 box21995_7_gram20
private theorem box21995_7_gram18_checked : box21995_7_gram18.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram18_run box21995_7_gram18_left_eq box21995_7_gram18_right_eq box21995_7_gram19_checked box21995_7_gram20_checked

def box21995_7_gram16 : Tree 12 := .split 0 0x0 1 11 (55945995645504) box21995_7_gram17 box21995_7_gram18
private theorem box21995_7_gram16_checked : box21995_7_gram16.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram16_run box21995_7_gram16_left_eq box21995_7_gram16_right_eq box21995_7_gram17_checked box21995_7_gram18_checked

def box21995_7_gram10 : Tree 12 := .split 0 0x0 0 5 (185233882200497) box21995_7_gram11 box21995_7_gram16
private theorem box21995_7_gram10_checked : box21995_7_gram10.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram10_run box21995_7_gram10_left_eq box21995_7_gram10_right_eq box21995_7_gram11_checked box21995_7_gram16_checked

def box21995_7_gram4 : Tree 12 := .split 0 0x0 1 11 (44346197587929) box21995_7_gram5 box21995_7_gram10
private theorem box21995_7_gram4_checked : box21995_7_gram4.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box21995_7_gram4_run box21995_7_gram4_left_eq box21995_7_gram4_right_eq box21995_7_gram5_checked box21995_7_gram10_checked

def box21995_7_gram2 : Tree 12 := .split 0 0x0 0 5 (163724394007018) box21995_7_gram3 box21995_7_gram4
theorem box21995_7_gram2_checked : box21995_7_gram2.checkToFrom row21995Orientation.signs (fun _ => false) box21995_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box21995_7_gram2_run box21995_7_gram2_left_eq box21995_7_gram2_right_eq box21995_7_gram3_checked box21995_7_gram4_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
