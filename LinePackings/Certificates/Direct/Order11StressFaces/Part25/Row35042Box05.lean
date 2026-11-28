module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part25.Row35042Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 35042 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box35042_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row35042Pattern row35042Cuts (196367059260328, 196796924326324)))).map Grid.toRows)
private def box35042_5_start : Option (Grid 11) := box35042_5_startRows.map Grid.ofRows
private theorem box35042_5_start_eq : (some (angleStart row35042Pattern row35042Cuts (196367059260328, 196796924326324))) = box35042_5_start := by decide +kernel

private def box35042_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_start.bind (run row35042Orientation.signs 8 0x3210a276a083825376a2a381954121303210a27673856385a18597a4a183548180315031439091402130))).map Grid.toRows)
private def box35042_5_gram0_run0 : Option (Grid 11) := box35042_5_gram0_run0Rows.map Grid.ofRows
private theorem box35042_5_gram0_run0_eq : (box35042_5_start.bind (run row35042Orientation.signs 8 0x3210a276a083825376a2a381954121303210a27673856385a18597a4a183548180315031439091402130)) = box35042_5_gram0_run0 := by decide +kernel

private def box35042_5_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram0_run0.bind (run row35042Orientation.signs 8 0x3210a276a083825376a2a381954121303210a27673856385a185))).map Grid.toRows)
private def box35042_5_gram0_run8 : Option (Grid 11) := box35042_5_gram0_run8Rows.map Grid.ofRows
private theorem box35042_5_gram0_run8_eq : (box35042_5_gram0_run0.bind (run row35042Orientation.signs 8 0x3210a276a083825376a2a381954121303210a27673856385a185)) = box35042_5_gram0_run8 := by decide +kernel

private def box35042_5_gram0_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram0_run8.bind (run row35042Orientation.signs 5 0x3210a276a083825376a2))).map Grid.toRows)
private def box35042_5_gram0_run16 : Option (Grid 11) := box35042_5_gram0_run16Rows.map Grid.ofRows
private theorem box35042_5_gram0_run16_eq : (box35042_5_gram0_run8.bind (run row35042Orientation.signs 5 0x3210a276a083825376a2)) = box35042_5_gram0_run16 := by decide +kernel

private theorem box35042_5_gram0_run : box35042_5_start.bind (run row35042Orientation.signs 21 0x3210a276a083825376a2a381954121303210a27673856385a18597a4a183548180315031439091402130) = box35042_5_gram0_run16 :=
  run_from_eq row35042Orientation.signs 8 13 0x3210a276a083825376a2a381954121303210a27673856385a18597a4a183548180315031439091402130 box35042_5_gram0_run0_eq (run_from_eq row35042Orientation.signs 8 5 0x3210a276a083825376a2a381954121303210a27673856385a185 box35042_5_gram0_run8_eq (box35042_5_gram0_run16_eq))

private def box35042_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram0_run16 0 0 3 7 (102002659822677) false).map Grid.toRows)
private def box35042_5_gram0_left : Option (Grid 11) := box35042_5_gram0_leftRows.map Grid.ofRows
private theorem box35042_5_gram0_left_eq : splitChild? row35042Orientation.signs box35042_5_gram0_run16 0 0 3 7 (102002659822677) false = box35042_5_gram0_left := by decide +kernel

private def box35042_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram0_run16 0 0 3 7 (102002659822677) true).map Grid.toRows)
private def box35042_5_gram0_right : Option (Grid 11) := box35042_5_gram0_rightRows.map Grid.ofRows
private theorem box35042_5_gram0_right_eq : splitChild? row35042Orientation.signs box35042_5_gram0_run16 0 0 3 7 (102002659822677) true = box35042_5_gram0_right := by decide +kernel

private def box35042_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram0_left.bind (run row35042Orientation.signs 3 0xa083a3877583))).map Grid.toRows)
private def box35042_5_gram1_run0 : Option (Grid 11) := box35042_5_gram1_run0Rows.map Grid.ofRows
private theorem box35042_5_gram1_run0_eq : (box35042_5_gram0_left.bind (run row35042Orientation.signs 3 0xa083a3877583)) = box35042_5_gram1_run0 := by decide +kernel

private theorem box35042_5_gram1_run : box35042_5_gram0_left.bind (run row35042Orientation.signs 3 0xa083a3877583) = box35042_5_gram1_run0 :=
  box35042_5_gram1_run0_eq

private def box35042_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram1_run0 0 0 1 7 (-70766703591856) false).map Grid.toRows)
private def box35042_5_gram1_left : Option (Grid 11) := box35042_5_gram1_leftRows.map Grid.ofRows
private theorem box35042_5_gram1_left_eq : splitChild? row35042Orientation.signs box35042_5_gram1_run0 0 0 1 7 (-70766703591856) false = box35042_5_gram1_left := by decide +kernel

private def box35042_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram1_run0 0 0 1 7 (-70766703591856) true).map Grid.toRows)
private def box35042_5_gram1_right : Option (Grid 11) := box35042_5_gram1_rightRows.map Grid.ofRows
private theorem box35042_5_gram1_right_eq : splitChild? row35042Orientation.signs box35042_5_gram1_run0 0 0 1 7 (-70766703591856) true = box35042_5_gram1_right := by decide +kernel

private def box35042_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram1_left.bind (run row35042Orientation.signs 8 0x98408471718484717184758184717184))).map Grid.toRows)
private def box35042_5_gram2_run0 : Option (Grid 11) := box35042_5_gram2_run0Rows.map Grid.ofRows
private theorem box35042_5_gram2_run0_eq : (box35042_5_gram1_left.bind (run row35042Orientation.signs 8 0x98408471718484717184758184717184)) = box35042_5_gram2_run0 := by decide +kernel

private theorem box35042_5_gram2_run : box35042_5_gram1_left.bind (run row35042Orientation.signs 8 0x98408471718484717184758184717184) = box35042_5_gram2_run0 :=
  box35042_5_gram2_run0_eq

private def box35042_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram2_run0 0 0 3 7 (55226688802203) false).map Grid.toRows)
private def box35042_5_gram2_left : Option (Grid 11) := box35042_5_gram2_leftRows.map Grid.ofRows
private theorem box35042_5_gram2_left_eq : splitChild? row35042Orientation.signs box35042_5_gram2_run0 0 0 3 7 (55226688802203) false = box35042_5_gram2_left := by decide +kernel

private def box35042_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram2_run0 0 0 3 7 (55226688802203) true).map Grid.toRows)
private def box35042_5_gram2_right : Option (Grid 11) := box35042_5_gram2_rightRows.map Grid.ofRows
private theorem box35042_5_gram2_right_eq : splitChild? row35042Orientation.signs box35042_5_gram2_run0 0 0 3 7 (55226688802203) true = box35042_5_gram2_right := by decide +kernel

private def box35042_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram2_left.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493a19343a995a8a38743757583a5737653))).map Grid.toRows)
private def box35042_5_gram3_run0 : Option (Grid 11) := box35042_5_gram3_run0Rows.map Grid.ofRows
private theorem box35042_5_gram3_run0_eq : (box35042_5_gram2_left.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493a19343a995a8a38743757583a5737653)) = box35042_5_gram3_run0 := by decide +kernel

private def box35042_5_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram3_run0.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493))).map Grid.toRows)
private def box35042_5_gram3_run8 : Option (Grid 11) := box35042_5_gram3_run8Rows.map Grid.ofRows
private theorem box35042_5_gram3_run8_eq : (box35042_5_gram3_run0.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493)) = box35042_5_gram3_run8 := by decide +kernel

private def box35042_5_gram3_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram3_run8.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a8))).map Grid.toRows)
private def box35042_5_gram3_run16 : Option (Grid 11) := box35042_5_gram3_run16Rows.map Grid.ofRows
private theorem box35042_5_gram3_run16_eq : (box35042_5_gram3_run8.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a8)) = box35042_5_gram3_run16 := by decide +kernel

private def box35042_5_gram3_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram3_run16.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193))).map Grid.toRows)
private def box35042_5_gram3_run24 : Option (Grid 11) := box35042_5_gram3_run24Rows.map Grid.ofRows
private theorem box35042_5_gram3_run24_eq : (box35042_5_gram3_run16.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193)) = box35042_5_gram3_run24 := by decide +kernel

private def box35042_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram3_run24.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a7))).map Grid.toRows)
private def box35042_5_gram3_run32 : Option (Grid 11) := box35042_5_gram3_run32Rows.map Grid.ofRows
private theorem box35042_5_gram3_run32_eq : (box35042_5_gram3_run24.bind (run row35042Orientation.signs 8 0xa197a16571949174a793a593957397a1974161a7)) = box35042_5_gram3_run32 := by decide +kernel

private def box35042_5_gram3_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram3_run32.bind (run row35042Orientation.signs 2 0xa197a165))).map Grid.toRows)
private def box35042_5_gram3_run40 : Option (Grid 11) := box35042_5_gram3_run40Rows.map Grid.ofRows
private theorem box35042_5_gram3_run40_eq : (box35042_5_gram3_run32.bind (run row35042Orientation.signs 2 0xa197a165)) = box35042_5_gram3_run40 := by decide +kernel

private theorem box35042_5_gram3_run : box35042_5_gram2_left.bind (run row35042Orientation.signs 42 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493a19343a995a8a38743757583a5737653) = box35042_5_gram3_run40 :=
  run_from_eq row35042Orientation.signs 8 34 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493a19343a995a8a38743757583a5737653 box35042_5_gram3_run0_eq (run_from_eq row35042Orientation.signs 8 26 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493 box35042_5_gram3_run8_eq (run_from_eq row35042Orientation.signs 8 18 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a8 box35042_5_gram3_run16_eq (run_from_eq row35042Orientation.signs 8 10 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193 box35042_5_gram3_run24_eq (run_from_eq row35042Orientation.signs 8 2 0xa197a16571949174a793a593957397a1974161a7 box35042_5_gram3_run32_eq (box35042_5_gram3_run40_eq)))))

def box35042_5_gram3 : Tree 11 := .close 42 0xa197a16571949174a793a593957397a1974161a77194a17491749753a49095a891a8a193a0838073a072983170949174975395a89831917497539540954191a8a276a493a19343a995a8a38743757583a5737653
private theorem box35042_5_gram3_checked : box35042_5_gram3.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box35042_5_gram3_run (by decide +kernel)

private def box35042_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram2_right.bind (run row35042Orientation.signs 4 0xa273637232505273))).map Grid.toRows)
private def box35042_5_gram4_run0 : Option (Grid 11) := box35042_5_gram4_run0Rows.map Grid.ofRows
private theorem box35042_5_gram4_run0_eq : (box35042_5_gram2_right.bind (run row35042Orientation.signs 4 0xa273637232505273)) = box35042_5_gram4_run0 := by decide +kernel

private theorem box35042_5_gram4_run : box35042_5_gram2_right.bind (run row35042Orientation.signs 4 0xa273637232505273) = box35042_5_gram4_run0 :=
  box35042_5_gram4_run0_eq

private def box35042_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram4_run0 0 0 1 7 (-109330149946367) false).map Grid.toRows)
private def box35042_5_gram4_left : Option (Grid 11) := box35042_5_gram4_leftRows.map Grid.ofRows
private theorem box35042_5_gram4_left_eq : splitChild? row35042Orientation.signs box35042_5_gram4_run0 0 0 1 7 (-109330149946367) false = box35042_5_gram4_left := by decide +kernel

private def box35042_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram4_run0 0 0 1 7 (-109330149946367) true).map Grid.toRows)
private def box35042_5_gram4_right : Option (Grid 11) := box35042_5_gram4_rightRows.map Grid.ofRows
private theorem box35042_5_gram4_right_eq : splitChild? row35042Orientation.signs box35042_5_gram4_run0 0 0 1 7 (-109330149946367) true = box35042_5_gram4_right := by decide +kernel

private def box35042_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram4_left.bind (run row35042Orientation.signs 8 0x632063a996a732a7a3976097a276967097407653327175417031))).map Grid.toRows)
private def box35042_5_gram5_run0 : Option (Grid 11) := box35042_5_gram5_run0Rows.map Grid.ofRows
private theorem box35042_5_gram5_run0_eq : (box35042_5_gram4_left.bind (run row35042Orientation.signs 8 0x632063a996a732a7a3976097a276967097407653327175417031)) = box35042_5_gram5_run0 := by decide +kernel

private def box35042_5_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram5_run0.bind (run row35042Orientation.signs 5 0x632063a996a732a7a397))).map Grid.toRows)
private def box35042_5_gram5_run8 : Option (Grid 11) := box35042_5_gram5_run8Rows.map Grid.ofRows
private theorem box35042_5_gram5_run8_eq : (box35042_5_gram5_run0.bind (run row35042Orientation.signs 5 0x632063a996a732a7a397)) = box35042_5_gram5_run8 := by decide +kernel

private theorem box35042_5_gram5_run : box35042_5_gram4_left.bind (run row35042Orientation.signs 13 0x632063a996a732a7a3976097a276967097407653327175417031) = box35042_5_gram5_run8 :=
  run_from_eq row35042Orientation.signs 8 5 0x632063a996a732a7a3976097a276967097407653327175417031 box35042_5_gram5_run0_eq (box35042_5_gram5_run8_eq)

def box35042_5_gram5 : Tree 11 := .close 13 0x632063a996a732a7a3976097a276967097407653327175417031
private theorem box35042_5_gram5_checked : box35042_5_gram5.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box35042_5_gram5_run (by decide +kernel)

private def box35042_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram4_right.bind (run row35042Orientation.signs 8 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8a19391a89840a2767653758184718271))).map Grid.toRows)
private def box35042_5_gram6_run0 : Option (Grid 11) := box35042_5_gram6_run0Rows.map Grid.ofRows
private theorem box35042_5_gram6_run0_eq : (box35042_5_gram4_right.bind (run row35042Orientation.signs 8 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8a19391a89840a2767653758184718271)) = box35042_5_gram6_run0 := by decide +kernel

private def box35042_5_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram6_run0.bind (run row35042Orientation.signs 8 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8))).map Grid.toRows)
private def box35042_5_gram6_run8 : Option (Grid 11) := box35042_5_gram6_run8Rows.map Grid.ofRows
private theorem box35042_5_gram6_run8_eq : (box35042_5_gram6_run0.bind (run row35042Orientation.signs 8 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8)) = box35042_5_gram6_run8 := by decide +kernel

private def box35042_5_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram6_run8.bind (run row35042Orientation.signs 5 0x91a896a7a193974191a8))).map Grid.toRows)
private def box35042_5_gram6_run16 : Option (Grid 11) := box35042_5_gram6_run16Rows.map Grid.ofRows
private theorem box35042_5_gram6_run16_eq : (box35042_5_gram6_run8.bind (run row35042Orientation.signs 5 0x91a896a7a193974191a8)) = box35042_5_gram6_run16 := by decide +kernel

private theorem box35042_5_gram6_run : box35042_5_gram4_right.bind (run row35042Orientation.signs 21 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8a19391a89840a2767653758184718271) = box35042_5_gram6_run16 :=
  run_from_eq row35042Orientation.signs 8 13 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8a19391a89840a2767653758184718271 box35042_5_gram6_run0_eq (run_from_eq row35042Orientation.signs 8 5 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8 box35042_5_gram6_run8_eq (box35042_5_gram6_run16_eq))

private def box35042_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram6_run16 0 0 3 7 (78614674312440) false).map Grid.toRows)
private def box35042_5_gram6_left : Option (Grid 11) := box35042_5_gram6_leftRows.map Grid.ofRows
private theorem box35042_5_gram6_left_eq : splitChild? row35042Orientation.signs box35042_5_gram6_run16 0 0 3 7 (78614674312440) false = box35042_5_gram6_left := by decide +kernel

private def box35042_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram6_run16 0 0 3 7 (78614674312440) true).map Grid.toRows)
private def box35042_5_gram6_right : Option (Grid 11) := box35042_5_gram6_rightRows.map Grid.ofRows
private theorem box35042_5_gram6_right_eq : splitChild? row35042Orientation.signs box35042_5_gram6_run16 0 0 3 7 (78614674312440) true = box35042_5_gram6_right := by decide +kernel

private def box35042_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram6_left.bind (run row35042Orientation.signs 8 0x706276a170a16051a74161a771a4a084a174a490a08380737653a0727031))).map Grid.toRows)
private def box35042_5_gram7_run0 : Option (Grid 11) := box35042_5_gram7_run0Rows.map Grid.ofRows
private theorem box35042_5_gram7_run0_eq : (box35042_5_gram6_left.bind (run row35042Orientation.signs 8 0x706276a170a16051a74161a771a4a084a174a490a08380737653a0727031)) = box35042_5_gram7_run0 := by decide +kernel

private def box35042_5_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram7_run0.bind (run row35042Orientation.signs 7 0x706276a170a16051a74161a771a4))).map Grid.toRows)
private def box35042_5_gram7_run8 : Option (Grid 11) := box35042_5_gram7_run8Rows.map Grid.ofRows
private theorem box35042_5_gram7_run8_eq : (box35042_5_gram7_run0.bind (run row35042Orientation.signs 7 0x706276a170a16051a74161a771a4)) = box35042_5_gram7_run8 := by decide +kernel

private theorem box35042_5_gram7_run : box35042_5_gram6_left.bind (run row35042Orientation.signs 15 0x706276a170a16051a74161a771a4a084a174a490a08380737653a0727031) = box35042_5_gram7_run8 :=
  run_from_eq row35042Orientation.signs 8 7 0x706276a170a16051a74161a771a4a084a174a490a08380737653a0727031 box35042_5_gram7_run0_eq (box35042_5_gram7_run8_eq)

def box35042_5_gram7 : Tree 11 := .close 15 0x706276a170a16051a74161a771a4a084a174a490a08380737653a0727031
private theorem box35042_5_gram7_checked : box35042_5_gram7.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box35042_5_gram7_run (by decide +kernel)

private def box35042_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram6_right.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276a1939783827380737653a37263727031))).map Grid.toRows)
private def box35042_5_gram8_run0 : Option (Grid 11) := box35042_5_gram8_run0Rows.map Grid.ofRows
private theorem box35042_5_gram8_run0_eq : (box35042_5_gram6_right.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276a1939783827380737653a37263727031)) = box35042_5_gram8_run0 := by decide +kernel

private def box35042_5_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram8_run0.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276))).map Grid.toRows)
private def box35042_5_gram8_run8 : Option (Grid 11) := box35042_5_gram8_run8Rows.map Grid.ofRows
private theorem box35042_5_gram8_run8_eq : (box35042_5_gram8_run0.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276)) = box35042_5_gram8_run8 := by decide +kernel

private def box35042_5_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram8_run8.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062))).map Grid.toRows)
private def box35042_5_gram8_run16 : Option (Grid 11) := box35042_5_gram8_run16Rows.map Grid.ofRows
private theorem box35042_5_gram8_run16_eq : (box35042_5_gram8_run8.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062)) = box35042_5_gram8_run16 := by decide +kernel

private def box35042_5_gram8_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram8_run16.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490))).map Grid.toRows)
private def box35042_5_gram8_run24 : Option (Grid 11) := box35042_5_gram8_run24Rows.map Grid.ofRows
private theorem box35042_5_gram8_run24_eq : (box35042_5_gram8_run16.bind (run row35042Orientation.signs 8 0xa741a42042a7a084a274a174a062a281a490)) = box35042_5_gram8_run24 := by decide +kernel

private def box35042_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram8_run24.bind (run row35042Orientation.signs 1 0xa741))).map Grid.toRows)
private def box35042_5_gram8_run32 : Option (Grid 11) := box35042_5_gram8_run32Rows.map Grid.ofRows
private theorem box35042_5_gram8_run32_eq : (box35042_5_gram8_run24.bind (run row35042Orientation.signs 1 0xa741)) = box35042_5_gram8_run32 := by decide +kernel

private theorem box35042_5_gram8_run : box35042_5_gram6_right.bind (run row35042Orientation.signs 33 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276a1939783827380737653a37263727031) = box35042_5_gram8_run32 :=
  run_from_eq row35042Orientation.signs 8 25 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276a1939783827380737653a37263727031 box35042_5_gram8_run0_eq (run_from_eq row35042Orientation.signs 8 17 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276 box35042_5_gram8_run8_eq (run_from_eq row35042Orientation.signs 8 9 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062 box35042_5_gram8_run16_eq (run_from_eq row35042Orientation.signs 8 1 0xa741a42042a7a084a274a174a062a281a490 box35042_5_gram8_run24_eq (box35042_5_gram8_run32_eq))))

def box35042_5_gram8 : Tree 11 := .close 33 0xa741a42042a7a084a274a174a062a281a490a497a0976097a1939783a073a372a062a281428140812180984096a76097a276a1939783827380737653a37263727031
private theorem box35042_5_gram8_checked : box35042_5_gram8.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box35042_5_gram8_run (by decide +kernel)

def box35042_5_gram6 : Tree 11 := .split 21 0x91a896a7a193974191a8a19391a8a19391a8a19391a8a19391a8a19391a89840a2767653758184718271 3 7 (78614674312440) box35042_5_gram7 box35042_5_gram8
private theorem box35042_5_gram6_checked : box35042_5_gram6.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box35042_5_gram6_run box35042_5_gram6_left_eq box35042_5_gram6_right_eq box35042_5_gram7_checked box35042_5_gram8_checked

def box35042_5_gram4 : Tree 11 := .split 4 0xa273637232505273 1 7 (-109330149946367) box35042_5_gram5 box35042_5_gram6
private theorem box35042_5_gram4_checked : box35042_5_gram4.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box35042_5_gram4_run box35042_5_gram4_left_eq box35042_5_gram4_right_eq box35042_5_gram5_checked box35042_5_gram6_checked

def box35042_5_gram2 : Tree 11 := .split 8 0x98408471718484717184758184717184 3 7 (55226688802203) box35042_5_gram3 box35042_5_gram4
private theorem box35042_5_gram2_checked : box35042_5_gram2.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box35042_5_gram2_run box35042_5_gram2_left_eq box35042_5_gram2_right_eq box35042_5_gram3_checked box35042_5_gram4_checked

private def box35042_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram1_right.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072a49070a4a0727031a490a07273817031))).map Grid.toRows)
private def box35042_5_gram9_run0 : Option (Grid 11) := box35042_5_gram9_run0Rows.map Grid.ofRows
private theorem box35042_5_gram9_run0_eq : (box35042_5_gram1_right.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072a49070a4a0727031a490a07273817031)) = box35042_5_gram9_run0 := by decide +kernel

private def box35042_5_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run0.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072))).map Grid.toRows)
private def box35042_5_gram9_run8 : Option (Grid 11) := box35042_5_gram9_run8Rows.map Grid.ofRows
private theorem box35042_5_gram9_run8_eq : (box35042_5_gram9_run0.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072)) = box35042_5_gram9_run8 := by decide +kernel

private def box35042_5_gram9_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run8.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a0838073))).map Grid.toRows)
private def box35042_5_gram9_run16 : Option (Grid 11) := box35042_5_gram9_run16Rows.map Grid.ofRows
private theorem box35042_5_gram9_run16_eq : (box35042_5_gram9_run8.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a0838073)) = box35042_5_gram9_run16 := by decide +kernel

private def box35042_5_gram9_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run16.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271))).map Grid.toRows)
private def box35042_5_gram9_run24 : Option (Grid 11) := box35042_5_gram9_run24Rows.map Grid.ofRows
private theorem box35042_5_gram9_run24_eq : (box35042_5_gram9_run16.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271)) = box35042_5_gram9_run24 := by decide +kernel

private def box35042_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run24.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4))).map Grid.toRows)
private def box35042_5_gram9_run32 : Option (Grid 11) := box35042_5_gram9_run32Rows.map Grid.ofRows
private theorem box35042_5_gram9_run32_eq : (box35042_5_gram9_run24.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4)) = box35042_5_gram9_run32 := by decide +kernel

private def box35042_5_gram9_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run32.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a371))).map Grid.toRows)
private def box35042_5_gram9_run40 : Option (Grid 11) := box35042_5_gram9_run40Rows.map Grid.ofRows
private theorem box35042_5_gram9_run40_eq : (box35042_5_gram9_run32.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a371)) = box35042_5_gram9_run40 := by decide +kernel

private def box35042_5_gram9_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run40.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083))).map Grid.toRows)
private def box35042_5_gram9_run48 : Option (Grid 11) := box35042_5_gram9_run48Rows.map Grid.ofRows
private theorem box35042_5_gram9_run48_eq : (box35042_5_gram9_run40.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083)) = box35042_5_gram9_run48 := by decide +kernel

private def box35042_5_gram9_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run48.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a7))).map Grid.toRows)
private def box35042_5_gram9_run56 : Option (Grid 11) := box35042_5_gram9_run56Rows.map Grid.ofRows
private theorem box35042_5_gram9_run56_eq : (box35042_5_gram9_run48.bind (run row35042Orientation.signs 8 0x806486545482845284718271645184a064a0a4902130321064a742a7)) = box35042_5_gram9_run56 := by decide +kernel

private def box35042_5_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram9_run56.bind (run row35042Orientation.signs 6 0x806486545482845284718271))).map Grid.toRows)
private def box35042_5_gram9_run64 : Option (Grid 11) := box35042_5_gram9_run64Rows.map Grid.ofRows
private theorem box35042_5_gram9_run64_eq : (box35042_5_gram9_run56.bind (run row35042Orientation.signs 6 0x806486545482845284718271)) = box35042_5_gram9_run64 := by decide +kernel

private theorem box35042_5_gram9_run : box35042_5_gram1_right.bind (run row35042Orientation.signs 70 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072a49070a4a0727031a490a07273817031) = box35042_5_gram9_run64 :=
  run_from_eq row35042Orientation.signs 8 62 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072a49070a4a0727031a490a07273817031 box35042_5_gram9_run0_eq (run_from_eq row35042Orientation.signs 8 54 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072 box35042_5_gram9_run8_eq (run_from_eq row35042Orientation.signs 8 46 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a0838073 box35042_5_gram9_run16_eq (run_from_eq row35042Orientation.signs 8 38 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271 box35042_5_gram9_run24_eq (run_from_eq row35042Orientation.signs 8 30 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4 box35042_5_gram9_run32_eq (run_from_eq row35042Orientation.signs 8 22 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a371 box35042_5_gram9_run40_eq (run_from_eq row35042Orientation.signs 8 14 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083 box35042_5_gram9_run48_eq (run_from_eq row35042Orientation.signs 8 6 0x806486545482845284718271645184a064a0a4902130321064a742a7 box35042_5_gram9_run56_eq (box35042_5_gram9_run64_eq))))))))

def box35042_5_gram9 : Tree 11 := .close 70 0x806486545482845284718271645184a064a0a4902130321064a742a761a721a752a6a27671a4a574a174a083807376a2a0726072a78175815481a37184a0a4902180a24042a7a27671a470a4a174a083807376a2a0727381a3718271a490a24042a771a470a4a174a08380738253a072a490327070a4a0838073a072a49070a4a0727031a490a07273817031
private theorem box35042_5_gram9_checked : box35042_5_gram9.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box35042_5_gram9_run (by decide +kernel)

def box35042_5_gram1 : Tree 11 := .split 3 0xa083a3877583 1 7 (-70766703591856) box35042_5_gram2 box35042_5_gram9
private theorem box35042_5_gram1_checked : box35042_5_gram1.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box35042_5_gram1_run box35042_5_gram1_left_eq box35042_5_gram1_right_eq box35042_5_gram2_checked box35042_5_gram9_checked

private def box35042_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram0_right.bind (run row35042Orientation.signs 2 0x71837083))).map Grid.toRows)
private def box35042_5_gram10_run0 : Option (Grid 11) := box35042_5_gram10_run0Rows.map Grid.ofRows
private theorem box35042_5_gram10_run0_eq : (box35042_5_gram0_right.bind (run row35042Orientation.signs 2 0x71837083)) = box35042_5_gram10_run0 := by decide +kernel

private theorem box35042_5_gram10_run : box35042_5_gram0_right.bind (run row35042Orientation.signs 2 0x71837083) = box35042_5_gram10_run0 :=
  box35042_5_gram10_run0_eq

private def box35042_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram10_run0 0 0 1 7 (-56182367585198) false).map Grid.toRows)
private def box35042_5_gram10_left : Option (Grid 11) := box35042_5_gram10_leftRows.map Grid.ofRows
private theorem box35042_5_gram10_left_eq : splitChild? row35042Orientation.signs box35042_5_gram10_run0 0 0 1 7 (-56182367585198) false = box35042_5_gram10_left := by decide +kernel

private def box35042_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram10_run0 0 0 1 7 (-56182367585198) true).map Grid.toRows)
private def box35042_5_gram10_right : Option (Grid 11) := box35042_5_gram10_rightRows.map Grid.ofRows
private theorem box35042_5_gram10_right_eq : splitChild? row35042Orientation.signs box35042_5_gram10_run0 0 0 1 7 (-56182367585198) true = box35042_5_gram10_right := by decide +kernel

private def box35042_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram10_left.bind (run row35042Orientation.signs 8 0x6372954095413250527391737653637275817381))).map Grid.toRows)
private def box35042_5_gram11_run0 : Option (Grid 11) := box35042_5_gram11_run0Rows.map Grid.ofRows
private theorem box35042_5_gram11_run0_eq : (box35042_5_gram10_left.bind (run row35042Orientation.signs 8 0x6372954095413250527391737653637275817381)) = box35042_5_gram11_run0 := by decide +kernel

private def box35042_5_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram11_run0.bind (run row35042Orientation.signs 2 0x63729540))).map Grid.toRows)
private def box35042_5_gram11_run8 : Option (Grid 11) := box35042_5_gram11_run8Rows.map Grid.ofRows
private theorem box35042_5_gram11_run8_eq : (box35042_5_gram11_run0.bind (run row35042Orientation.signs 2 0x63729540)) = box35042_5_gram11_run8 := by decide +kernel

private theorem box35042_5_gram11_run : box35042_5_gram10_left.bind (run row35042Orientation.signs 10 0x6372954095413250527391737653637275817381) = box35042_5_gram11_run8 :=
  run_from_eq row35042Orientation.signs 8 2 0x6372954095413250527391737653637275817381 box35042_5_gram11_run0_eq (box35042_5_gram11_run8_eq)

private def box35042_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram11_run8 0 0 1 7 (-88018322251929) false).map Grid.toRows)
private def box35042_5_gram11_left : Option (Grid 11) := box35042_5_gram11_leftRows.map Grid.ofRows
private theorem box35042_5_gram11_left_eq : splitChild? row35042Orientation.signs box35042_5_gram11_run8 0 0 1 7 (-88018322251929) false = box35042_5_gram11_left := by decide +kernel

private def box35042_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram11_run8 0 0 1 7 (-88018322251929) true).map Grid.toRows)
private def box35042_5_gram11_right : Option (Grid 11) := box35042_5_gram11_rightRows.map Grid.ofRows
private theorem box35042_5_gram11_right_eq : splitChild? row35042Orientation.signs box35042_5_gram11_run8 0 0 1 7 (-88018322251929) true = box35042_5_gram11_right := by decide +kernel

private def box35042_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram11_left.bind (run row35042Orientation.signs 8 0x91749173976096a79753765395437381438184715471437175317031))).map Grid.toRows)
private def box35042_5_gram12_run0 : Option (Grid 11) := box35042_5_gram12_run0Rows.map Grid.ofRows
private theorem box35042_5_gram12_run0_eq : (box35042_5_gram11_left.bind (run row35042Orientation.signs 8 0x91749173976096a79753765395437381438184715471437175317031)) = box35042_5_gram12_run0 := by decide +kernel

private def box35042_5_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram12_run0.bind (run row35042Orientation.signs 6 0x91749173976096a797537653))).map Grid.toRows)
private def box35042_5_gram12_run8 : Option (Grid 11) := box35042_5_gram12_run8Rows.map Grid.ofRows
private theorem box35042_5_gram12_run8_eq : (box35042_5_gram12_run0.bind (run row35042Orientation.signs 6 0x91749173976096a797537653)) = box35042_5_gram12_run8 := by decide +kernel

private theorem box35042_5_gram12_run : box35042_5_gram11_left.bind (run row35042Orientation.signs 14 0x91749173976096a79753765395437381438184715471437175317031) = box35042_5_gram12_run8 :=
  run_from_eq row35042Orientation.signs 8 6 0x91749173976096a79753765395437381438184715471437175317031 box35042_5_gram12_run0_eq (box35042_5_gram12_run8_eq)

def box35042_5_gram12 : Tree 11 := .close 14 0x91749173976096a79753765395437381438184715471437175317031
private theorem box35042_5_gram12_checked : box35042_5_gram12.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box35042_5_gram12_run (by decide +kernel)

private def box35042_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram11_right.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a27680737653738143818471437132717031))).map Grid.toRows)
private def box35042_5_gram13_run0 : Option (Grid 11) := box35042_5_gram13_run0Rows.map Grid.ofRows
private theorem box35042_5_gram13_run0_eq : (box35042_5_gram11_right.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a27680737653738143818471437132717031)) = box35042_5_gram13_run0 := by decide +kernel

private def box35042_5_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram13_run0.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a276))).map Grid.toRows)
private def box35042_5_gram13_run8 : Option (Grid 11) := box35042_5_gram13_run8Rows.map Grid.ofRows
private theorem box35042_5_gram13_run8_eq : (box35042_5_gram13_run0.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a276)) = box35042_5_gram13_run8 := by decide +kernel

private def box35042_5_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram13_run8.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783))).map Grid.toRows)
private def box35042_5_gram13_run16 : Option (Grid 11) := box35042_5_gram13_run16Rows.map Grid.ofRows
private theorem box35042_5_gram13_run16_eq : (box35042_5_gram13_run8.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783)) = box35042_5_gram13_run16 := by decide +kernel

private def box35042_5_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram13_run16.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a7))).map Grid.toRows)
private def box35042_5_gram13_run24 : Option (Grid 11) := box35042_5_gram13_run24Rows.map Grid.ofRows
private theorem box35042_5_gram13_run24_eq : (box35042_5_gram13_run16.bind (run row35042Orientation.signs 8 0xa084807370a27382a06282a1a281827132712130321021a7)) = box35042_5_gram13_run24 := by decide +kernel

private def box35042_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram13_run24.bind (run row35042Orientation.signs 4 0xa084807370a27382))).map Grid.toRows)
private def box35042_5_gram13_run32 : Option (Grid 11) := box35042_5_gram13_run32Rows.map Grid.ofRows
private theorem box35042_5_gram13_run32_eq : (box35042_5_gram13_run24.bind (run row35042Orientation.signs 4 0xa084807370a27382)) = box35042_5_gram13_run32 := by decide +kernel

private theorem box35042_5_gram13_run : box35042_5_gram11_right.bind (run row35042Orientation.signs 36 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a27680737653738143818471437132717031) = box35042_5_gram13_run32 :=
  run_from_eq row35042Orientation.signs 8 28 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a27680737653738143818471437132717031 box35042_5_gram13_run0_eq (run_from_eq row35042Orientation.signs 8 20 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a276 box35042_5_gram13_run8_eq (run_from_eq row35042Orientation.signs 8 12 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783 box35042_5_gram13_run16_eq (run_from_eq row35042Orientation.signs 8 4 0xa084807370a27382a06282a1a281827132712130321021a7 box35042_5_gram13_run24_eq (box35042_5_gram13_run32_eq))))

def box35042_5_gram13 : Tree 11 := .close 36 0xa084807370a27382a06282a1a281827132712130321021a76097a084a174a490218096a7a4979783a083a07270818271403198402130a27680737653738143818471437132717031
private theorem box35042_5_gram13_checked : box35042_5_gram13.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box35042_5_gram13_run (by decide +kernel)

def box35042_5_gram11 : Tree 11 := .split 10 0x6372954095413250527391737653637275817381 1 7 (-88018322251929) box35042_5_gram12 box35042_5_gram13
private theorem box35042_5_gram11_checked : box35042_5_gram11.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box35042_5_gram11_run box35042_5_gram11_left_eq box35042_5_gram11_right_eq box35042_5_gram12_checked box35042_5_gram13_checked

private def box35042_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram10_right.bind (run row35042Orientation.signs 8 0x3210985321809540a0725481708184718271))).map Grid.toRows)
private def box35042_5_gram14_run0 : Option (Grid 11) := box35042_5_gram14_run0Rows.map Grid.ofRows
private theorem box35042_5_gram14_run0_eq : (box35042_5_gram10_right.bind (run row35042Orientation.signs 8 0x3210985321809540a0725481708184718271)) = box35042_5_gram14_run0 := by decide +kernel

private def box35042_5_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram14_run0.bind (run row35042Orientation.signs 1 0x3210))).map Grid.toRows)
private def box35042_5_gram14_run8 : Option (Grid 11) := box35042_5_gram14_run8Rows.map Grid.ofRows
private theorem box35042_5_gram14_run8_eq : (box35042_5_gram14_run0.bind (run row35042Orientation.signs 1 0x3210)) = box35042_5_gram14_run8 := by decide +kernel

private theorem box35042_5_gram14_run : box35042_5_gram10_right.bind (run row35042Orientation.signs 9 0x3210985321809540a0725481708184718271) = box35042_5_gram14_run8 :=
  run_from_eq row35042Orientation.signs 8 1 0x3210985321809540a0725481708184718271 box35042_5_gram14_run0_eq (box35042_5_gram14_run8_eq)

private def box35042_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram14_run8 0 0 3 7 (147891445946132) false).map Grid.toRows)
private def box35042_5_gram14_left : Option (Grid 11) := box35042_5_gram14_leftRows.map Grid.ofRows
private theorem box35042_5_gram14_left_eq : splitChild? row35042Orientation.signs box35042_5_gram14_run8 0 0 3 7 (147891445946132) false = box35042_5_gram14_left := by decide +kernel

private def box35042_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram14_run8 0 0 3 7 (147891445946132) true).map Grid.toRows)
private def box35042_5_gram14_right : Option (Grid 11) := box35042_5_gram14_rightRows.map Grid.ofRows
private theorem box35042_5_gram14_right_eq : splitChild? row35042Orientation.signs box35042_5_gram14_run8 0 0 3 7 (147891445946132) true = box35042_5_gram14_right := by decide +kernel

private theorem box35042_5_gram15_run : box35042_5_gram14_left.bind (run row35042Orientation.signs 0 0x0) = box35042_5_gram14_left :=
  run_from_zero row35042Orientation.signs 0 box35042_5_gram14_left

private def box35042_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram14_left 0 0 1 7 (-24346412918467) false).map Grid.toRows)
private def box35042_5_gram15_left : Option (Grid 11) := box35042_5_gram15_leftRows.map Grid.ofRows
private theorem box35042_5_gram15_left_eq : splitChild? row35042Orientation.signs box35042_5_gram14_left 0 0 1 7 (-24346412918467) false = box35042_5_gram15_left := by decide +kernel

private def box35042_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row35042Orientation.signs box35042_5_gram14_left 0 0 1 7 (-24346412918467) true).map Grid.toRows)
private def box35042_5_gram15_right : Option (Grid 11) := box35042_5_gram15_rightRows.map Grid.ofRows
private theorem box35042_5_gram15_right_eq : splitChild? row35042Orientation.signs box35042_5_gram14_left 0 0 1 7 (-24346412918467) true = box35042_5_gram15_right := by decide +kernel

private def box35042_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram15_left.bind (run row35042Orientation.signs 8 0xa084807370a27382a072a762703282a1a2818271a4902130321021a7a184a084a174a490a07284717031))).map Grid.toRows)
private def box35042_5_gram16_run0 : Option (Grid 11) := box35042_5_gram16_run0Rows.map Grid.ofRows
private theorem box35042_5_gram16_run0_eq : (box35042_5_gram15_left.bind (run row35042Orientation.signs 8 0xa084807370a27382a072a762703282a1a2818271a4902130321021a7a184a084a174a490a07284717031)) = box35042_5_gram16_run0 := by decide +kernel

private def box35042_5_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram16_run0.bind (run row35042Orientation.signs 8 0xa084807370a27382a072a762703282a1a2818271a49021303210))).map Grid.toRows)
private def box35042_5_gram16_run8 : Option (Grid 11) := box35042_5_gram16_run8Rows.map Grid.ofRows
private theorem box35042_5_gram16_run8_eq : (box35042_5_gram16_run0.bind (run row35042Orientation.signs 8 0xa084807370a27382a072a762703282a1a2818271a49021303210)) = box35042_5_gram16_run8 := by decide +kernel

private def box35042_5_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram16_run8.bind (run row35042Orientation.signs 5 0xa084807370a27382a072))).map Grid.toRows)
private def box35042_5_gram16_run16 : Option (Grid 11) := box35042_5_gram16_run16Rows.map Grid.ofRows
private theorem box35042_5_gram16_run16_eq : (box35042_5_gram16_run8.bind (run row35042Orientation.signs 5 0xa084807370a27382a072)) = box35042_5_gram16_run16 := by decide +kernel

private theorem box35042_5_gram16_run : box35042_5_gram15_left.bind (run row35042Orientation.signs 21 0xa084807370a27382a072a762703282a1a2818271a4902130321021a7a184a084a174a490a07284717031) = box35042_5_gram16_run16 :=
  run_from_eq row35042Orientation.signs 8 13 0xa084807370a27382a072a762703282a1a2818271a4902130321021a7a184a084a174a490a07284717031 box35042_5_gram16_run0_eq (run_from_eq row35042Orientation.signs 8 5 0xa084807370a27382a072a762703282a1a2818271a49021303210 box35042_5_gram16_run8_eq (box35042_5_gram16_run16_eq))

def box35042_5_gram16 : Tree 11 := .close 21 0xa084807370a27382a072a762703282a1a2818271a4902130321021a7a184a084a174a490a07284717031
private theorem box35042_5_gram16_checked : box35042_5_gram16.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box35042_5_gram16_run (by decide +kernel)

private def box35042_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram15_right.bind (run row35042Orientation.signs 8 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490a370a072758154818471437182717031))).map Grid.toRows)
private def box35042_5_gram17_run0 : Option (Grid 11) := box35042_5_gram17_run0Rows.map Grid.ofRows
private theorem box35042_5_gram17_run0_eq : (box35042_5_gram15_right.bind (run row35042Orientation.signs 8 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490a370a072758154818471437182717031)) = box35042_5_gram17_run0 := by decide +kernel

private def box35042_5_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram17_run0.bind (run row35042Orientation.signs 8 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490))).map Grid.toRows)
private def box35042_5_gram17_run8 : Option (Grid 11) := box35042_5_gram17_run8Rows.map Grid.ofRows
private theorem box35042_5_gram17_run8_eq : (box35042_5_gram17_run0.bind (run row35042Orientation.signs 8 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490)) = box35042_5_gram17_run8 := by decide +kernel

private def box35042_5_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram17_run8.bind (run row35042Orientation.signs 8 0x5142543242512130321042a721a752a6a276a574))).map Grid.toRows)
private def box35042_5_gram17_run16 : Option (Grid 11) := box35042_5_gram17_run16Rows.map Grid.ofRows
private theorem box35042_5_gram17_run16_eq : (box35042_5_gram17_run8.bind (run row35042Orientation.signs 8 0x5142543242512130321042a721a752a6a276a574)) = box35042_5_gram17_run16 := by decide +kernel

private def box35042_5_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram17_run16.bind (run row35042Orientation.signs 2 0x51425432))).map Grid.toRows)
private def box35042_5_gram17_run24 : Option (Grid 11) := box35042_5_gram17_run24Rows.map Grid.ofRows
private theorem box35042_5_gram17_run24_eq : (box35042_5_gram17_run16.bind (run row35042Orientation.signs 2 0x51425432)) = box35042_5_gram17_run24 := by decide +kernel

private theorem box35042_5_gram17_run : box35042_5_gram15_right.bind (run row35042Orientation.signs 26 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490a370a072758154818471437182717031) = box35042_5_gram17_run24 :=
  run_from_eq row35042Orientation.signs 8 18 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490a370a072758154818471437182717031 box35042_5_gram17_run0_eq (run_from_eq row35042Orientation.signs 8 10 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490 box35042_5_gram17_run8_eq (run_from_eq row35042Orientation.signs 8 2 0x5142543242512130321042a721a752a6a276a574 box35042_5_gram17_run16_eq (box35042_5_gram17_run24_eq)))

def box35042_5_gram17 : Tree 11 := .close 26 0x5142543242512130321042a721a752a6a276a574a17476a2a781a281a490a174a083a490a370a072758154818471437182717031
private theorem box35042_5_gram17_checked : box35042_5_gram17.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box35042_5_gram17_run (by decide +kernel)

def box35042_5_gram15 : Tree 11 := .split 0 0x0 1 7 (-24346412918467) box35042_5_gram16 box35042_5_gram17
private theorem box35042_5_gram15_checked : box35042_5_gram15.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box35042_5_gram15_run box35042_5_gram15_left_eq box35042_5_gram15_right_eq box35042_5_gram16_checked box35042_5_gram17_checked

private def box35042_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram14_right.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130a4973287a19397837183708391434371))).map Grid.toRows)
private def box35042_5_gram18_run0 : Option (Grid 11) := box35042_5_gram18_run0Rows.map Grid.ofRows
private theorem box35042_5_gram18_run0_eq : (box35042_5_gram14_right.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130a4973287a19397837183708391434371)) = box35042_5_gram18_run0 := by decide +kernel

private def box35042_5_gram18_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram18_run0.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130))).map Grid.toRows)
private def box35042_5_gram18_run8 : Option (Grid 11) := box35042_5_gram18_run8Rows.map Grid.ofRows
private theorem box35042_5_gram18_run8_eq : (box35042_5_gram18_run0.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130)) = box35042_5_gram18_run8 := by decide +kernel

private def box35042_5_gram18_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram18_run8.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a0838073))).map Grid.toRows)
private def box35042_5_gram18_run16 : Option (Grid 11) := box35042_5_gram18_run16Rows.map Grid.ofRows
private theorem box35042_5_gram18_run16_eq : (box35042_5_gram18_run8.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a0838073)) = box35042_5_gram18_run16 := by decide +kernel

private def box35042_5_gram18_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram18_run16.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271))).map Grid.toRows)
private def box35042_5_gram18_run24 : Option (Grid 11) := box35042_5_gram18_run24Rows.map Grid.ofRows
private theorem box35042_5_gram18_run24_eq : (box35042_5_gram18_run16.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271)) = box35042_5_gram18_run24 := by decide +kernel

private def box35042_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram18_run24.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a276))).map Grid.toRows)
private def box35042_5_gram18_run32 : Option (Grid 11) := box35042_5_gram18_run32Rows.map Grid.ofRows
private theorem box35042_5_gram18_run32_eq : (box35042_5_gram18_run24.bind (run row35042Orientation.signs 8 0x625152412130321021a842a761a7a19752a6a276)) = box35042_5_gram18_run32 := by decide +kernel

private def box35042_5_gram18_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box35042_5_gram18_run32.bind (run row35042Orientation.signs 2 0x62515241))).map Grid.toRows)
private def box35042_5_gram18_run40 : Option (Grid 11) := box35042_5_gram18_run40Rows.map Grid.ofRows
private theorem box35042_5_gram18_run40_eq : (box35042_5_gram18_run32.bind (run row35042Orientation.signs 2 0x62515241)) = box35042_5_gram18_run40 := by decide +kernel

private theorem box35042_5_gram18_run : box35042_5_gram14_right.bind (run row35042Orientation.signs 42 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130a4973287a19397837183708391434371) = box35042_5_gram18_run40 :=
  run_from_eq row35042Orientation.signs 8 34 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130a4973287a19397837183708391434371 box35042_5_gram18_run0_eq (run_from_eq row35042Orientation.signs 8 26 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130 box35042_5_gram18_run8_eq (run_from_eq row35042Orientation.signs 8 18 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a0838073 box35042_5_gram18_run16_eq (run_from_eq row35042Orientation.signs 8 10 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271 box35042_5_gram18_run24_eq (run_from_eq row35042Orientation.signs 8 2 0x625152412130321021a842a761a7a19752a6a276 box35042_5_gram18_run32_eq (box35042_5_gram18_run40_eq)))))

def box35042_5_gram18 : Tree 11 := .close 42 0x625152412130321021a842a761a7a19752a6a27671a4a193a54376a2a182a172a2818271a490a34021303210a276a193a083807376a2a072a3817381a2818271a4902130a4973287a19397837183708391434371
private theorem box35042_5_gram18_checked : box35042_5_gram18.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box35042_5_gram18_run (by decide +kernel)

def box35042_5_gram14 : Tree 11 := .split 9 0x3210985321809540a0725481708184718271 3 7 (147891445946132) box35042_5_gram15 box35042_5_gram18
private theorem box35042_5_gram14_checked : box35042_5_gram14.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box35042_5_gram14_run box35042_5_gram14_left_eq box35042_5_gram14_right_eq box35042_5_gram15_checked box35042_5_gram18_checked

def box35042_5_gram10 : Tree 11 := .split 2 0x71837083 1 7 (-56182367585198) box35042_5_gram11 box35042_5_gram14
private theorem box35042_5_gram10_checked : box35042_5_gram10.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box35042_5_gram10_run box35042_5_gram10_left_eq box35042_5_gram10_right_eq box35042_5_gram11_checked box35042_5_gram14_checked

def box35042_5_gram0 : Tree 11 := .split 21 0x3210a276a083825376a2a381954121303210a27673856385a18597a4a183548180315031439091402130 3 7 (102002659822677) box35042_5_gram1 box35042_5_gram10
private theorem box35042_5_gram0_checked : box35042_5_gram0.checkToFrom row35042Orientation.signs (fun _ => false) box35042_5_start = true :=
  Tree.checkToFrom_split_eq box35042_5_gram0_run box35042_5_gram0_left_eq box35042_5_gram0_right_eq box35042_5_gram1_checked box35042_5_gram10_checked

def box35042_5 : CoherenceTree 11 := .box box35042_5_gram0

theorem box35042_5_checked : box35042_5.withAngles row35042Pattern row35042Orientation.signs row35042Cuts
    (fun _ _ => false) (196367059260328, 196796924326324) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row35042Pattern) (s := row35042Orientation.signs) (cuts := row35042Cuts)
    (finish := (fun _ _ => false)) (b := (196367059260328, 196796924326324)) (t := box35042_5_gram0)
    box35042_5_start_eq box35042_5_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
