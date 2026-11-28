module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box12107_7_start : Option (Grid 12) := box12107_7_startRows.map Grid.ofRows
private theorem box12107_7_start_eq : (some (angleStart row12107Pattern row12107Cuts (206373934487043, 206743370393976))) = box12107_7_start := by decide +kernel

private def box12107_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_start.bind (run row12107Orientation.signs 25 0x21303210b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29643912130321092b6b29661949174b083))).map Grid.toRows)
private def box12107_7_gram0_run0 : Option (Grid 12) := box12107_7_gram0_run0Rows.map Grid.ofRows
private theorem box12107_7_gram0_run0_eq : (box12107_7_start.bind (run row12107Orientation.signs 25 0x21303210b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29643912130321092b6b29661949174b083)) = box12107_7_gram0_run0 := by decide +kernel

private theorem box12107_7_gram0_run : box12107_7_start.bind (run row12107Orientation.signs 25 0x21303210b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29643912130321092b6b29661949174b083) = box12107_7_gram0_run0 :=
  box12107_7_gram0_run0_eq

private def box12107_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram0_run0 0 0 4 8 (118540806194095) false).map Grid.toRows)
private def box12107_7_gram0_left : Option (Grid 12) := box12107_7_gram0_leftRows.map Grid.ofRows
private theorem box12107_7_gram0_left_eq : splitChild? row12107Orientation.signs box12107_7_gram0_run0 0 0 4 8 (118540806194095) false = box12107_7_gram0_left := by decide +kernel

private def box12107_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram0_run0 0 0 4 8 (118540806194095) true).map Grid.toRows)
private def box12107_7_gram0_right : Option (Grid 12) := box12107_7_gram0_rightRows.map Grid.ofRows
private theorem box12107_7_gram0_right_eq : splitChild? row12107Orientation.signs box12107_7_gram0_run0 0 0 4 8 (118540806194095) true = box12107_7_gram0_right := by decide +kernel

private def box12107_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram0_left.bind (run row12107Orientation.signs 16 0x9341b480b0844031431040314310403172304310849170814031431081944031))).map Grid.toRows)
private def box12107_7_gram1_run0 : Option (Grid 12) := box12107_7_gram1_run0Rows.map Grid.ofRows
private theorem box12107_7_gram1_run0_eq : (box12107_7_gram0_left.bind (run row12107Orientation.signs 16 0x9341b480b0844031431040314310403172304310849170814031431081944031)) = box12107_7_gram1_run0 := by decide +kernel

private theorem box12107_7_gram1_run : box12107_7_gram0_left.bind (run row12107Orientation.signs 16 0x9341b480b0844031431040314310403172304310849170814031431081944031) = box12107_7_gram1_run0 :=
  box12107_7_gram1_run0_eq

private def box12107_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram1_run0 0 0 4 11 (-130912714511665) false).map Grid.toRows)
private def box12107_7_gram1_left : Option (Grid 12) := box12107_7_gram1_leftRows.map Grid.ofRows
private theorem box12107_7_gram1_left_eq : splitChild? row12107Orientation.signs box12107_7_gram1_run0 0 0 4 11 (-130912714511665) false = box12107_7_gram1_left := by decide +kernel

private def box12107_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram1_run0 0 0 4 11 (-130912714511665) true).map Grid.toRows)
private def box12107_7_gram1_right : Option (Grid 12) := box12107_7_gram1_rightRows.map Grid.ofRows
private theorem box12107_7_gram1_right_eq : splitChild? row12107Orientation.signs box12107_7_gram1_run0 0 0 4 11 (-130912714511665) true = box12107_7_gram1_right := by decide +kernel

private def box12107_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram1_left.bind (run row12107Orientation.signs 3 0x8194917474ba))).map Grid.toRows)
private def box12107_7_gram2_run0 : Option (Grid 12) := box12107_7_gram2_run0Rows.map Grid.ofRows
private theorem box12107_7_gram2_run0_eq : (box12107_7_gram1_left.bind (run row12107Orientation.signs 3 0x8194917474ba)) = box12107_7_gram2_run0 := by decide +kernel

private theorem box12107_7_gram2_run : box12107_7_gram1_left.bind (run row12107Orientation.signs 3 0x8194917474ba) = box12107_7_gram2_run0 :=
  box12107_7_gram2_run0_eq

private def box12107_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram2_run0 0 0 4 8 (76862125986538) false).map Grid.toRows)
private def box12107_7_gram2_left : Option (Grid 12) := box12107_7_gram2_leftRows.map Grid.ofRows
private theorem box12107_7_gram2_left_eq : splitChild? row12107Orientation.signs box12107_7_gram2_run0 0 0 4 8 (76862125986538) false = box12107_7_gram2_left := by decide +kernel

private def box12107_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram2_run0 0 0 4 8 (76862125986538) true).map Grid.toRows)
private def box12107_7_gram2_right : Option (Grid 12) := box12107_7_gram2_rightRows.map Grid.ofRows
private theorem box12107_7_gram2_right_eq : splitChild? row12107Orientation.signs box12107_7_gram2_run0 0 0 4 8 (76862125986538) true = box12107_7_gram2_right := by decide +kernel

private def box12107_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram2_left.bind (run row12107Orientation.signs 32 0x219792b672b6b296b285728576a4879497849174748382b1879184914391938192718741b180723021304310321075b821b8b19481947194b1849184708440818741))).map Grid.toRows)
private def box12107_7_gram3_run0 : Option (Grid 12) := box12107_7_gram3_run0Rows.map Grid.ofRows
private theorem box12107_7_gram3_run0_eq : (box12107_7_gram2_left.bind (run row12107Orientation.signs 32 0x219792b672b6b296b285728576a4879497849174748382b1879184914391938192718741b180723021304310321075b821b8b19481947194b1849184708440818741)) = box12107_7_gram3_run0 := by decide +kernel

private def box12107_7_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram3_run0.bind (run row12107Orientation.signs 1 0x2197))).map Grid.toRows)
private def box12107_7_gram3_run32 : Option (Grid 12) := box12107_7_gram3_run32Rows.map Grid.ofRows
private theorem box12107_7_gram3_run32_eq : (box12107_7_gram3_run0.bind (run row12107Orientation.signs 1 0x2197)) = box12107_7_gram3_run32 := by decide +kernel

private theorem box12107_7_gram3_run : box12107_7_gram2_left.bind (run row12107Orientation.signs 33 0x219792b672b6b296b285728576a4879497849174748382b1879184914391938192718741b180723021304310321075b821b8b19481947194b1849184708440818741) = box12107_7_gram3_run32 :=
  run_from_eq row12107Orientation.signs 32 1 0x219792b672b6b296b285728576a4879497849174748382b1879184914391938192718741b180723021304310321075b821b8b19481947194b1849184708440818741 box12107_7_gram3_run0_eq (box12107_7_gram3_run32_eq)

def box12107_7_gram3 : Tree 12 := .close 33 0x219792b672b6b296b285728576a4879497849174748382b1879184914391938192718741b180723021304310321075b821b8b19481947194b1849184708440818741
private theorem box12107_7_gram3_checked : box12107_7_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_7_gram3_run (by decide +kernel)

private def box12107_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram2_right.bind (run row12107Orientation.signs 1 0x6084))).map Grid.toRows)
private def box12107_7_gram4_run0 : Option (Grid 12) := box12107_7_gram4_run0Rows.map Grid.ofRows
private theorem box12107_7_gram4_run0_eq : (box12107_7_gram2_right.bind (run row12107Orientation.signs 1 0x6084)) = box12107_7_gram4_run0 := by decide +kernel

private theorem box12107_7_gram4_run : box12107_7_gram2_right.bind (run row12107Orientation.signs 1 0x6084) = box12107_7_gram4_run0 :=
  box12107_7_gram4_run0_eq

private def box12107_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram4_run0 0 0 4 11 (-168828042452821) false).map Grid.toRows)
private def box12107_7_gram4_left : Option (Grid 12) := box12107_7_gram4_leftRows.map Grid.ofRows
private theorem box12107_7_gram4_left_eq : splitChild? row12107Orientation.signs box12107_7_gram4_run0 0 0 4 11 (-168828042452821) false = box12107_7_gram4_left := by decide +kernel

private def box12107_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram4_run0 0 0 4 11 (-168828042452821) true).map Grid.toRows)
private def box12107_7_gram4_right : Option (Grid 12) := box12107_7_gram4_rightRows.map Grid.ofRows
private theorem box12107_7_gram4_right_eq : splitChild? row12107Orientation.signs box12107_7_gram4_run0 0 0 4 11 (-168828042452821) true = box12107_7_gram4_right := by decide +kernel

private def box12107_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram4_left.bind (run row12107Orientation.signs 12 0x403161a443916120a197869481949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_7_gram5_run0 : Option (Grid 12) := box12107_7_gram5_run0Rows.map Grid.ofRows
private theorem box12107_7_gram5_run0_eq : (box12107_7_gram4_left.bind (run row12107Orientation.signs 12 0x403161a443916120a197869481949174a96474ba64b9a9b4)) = box12107_7_gram5_run0 := by decide +kernel

private theorem box12107_7_gram5_run : box12107_7_gram4_left.bind (run row12107Orientation.signs 12 0x403161a443916120a197869481949174a96474ba64b9a9b4) = box12107_7_gram5_run0 :=
  box12107_7_gram5_run0_eq

private def box12107_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram5_run0 0 0 4 8 (97701466090316) false).map Grid.toRows)
private def box12107_7_gram5_left : Option (Grid 12) := box12107_7_gram5_leftRows.map Grid.ofRows
private theorem box12107_7_gram5_left_eq : splitChild? row12107Orientation.signs box12107_7_gram5_run0 0 0 4 8 (97701466090316) false = box12107_7_gram5_left := by decide +kernel

private def box12107_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram5_run0 0 0 4 8 (97701466090316) true).map Grid.toRows)
private def box12107_7_gram5_right : Option (Grid 12) := box12107_7_gram5_rightRows.map Grid.ofRows
private theorem box12107_7_gram5_right_eq : splitChild? row12107Orientation.signs box12107_7_gram5_run0 0 0 4 8 (97701466090316) true = box12107_7_gram5_right := by decide +kernel

private def box12107_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram5_left.bind (run row12107Orientation.signs 27 0x705272919271972172b02160b230723061306310b3a7b08470846084a364408180416310431087948694819463849184608440818640))).map Grid.toRows)
private def box12107_7_gram6_run0 : Option (Grid 12) := box12107_7_gram6_run0Rows.map Grid.ofRows
private theorem box12107_7_gram6_run0_eq : (box12107_7_gram5_left.bind (run row12107Orientation.signs 27 0x705272919271972172b02160b230723061306310b3a7b08470846084a364408180416310431087948694819463849184608440818640)) = box12107_7_gram6_run0 := by decide +kernel

private theorem box12107_7_gram6_run : box12107_7_gram5_left.bind (run row12107Orientation.signs 27 0x705272919271972172b02160b230723061306310b3a7b08470846084a364408180416310431087948694819463849184608440818640) = box12107_7_gram6_run0 :=
  box12107_7_gram6_run0_eq

def box12107_7_gram6 : Tree 12 := .close 27 0x705272919271972172b02160b230723061306310b3a7b08470846084a364408180416310431087948694819463849184608440818640
private theorem box12107_7_gram6_checked : box12107_7_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram5_left = true :=
  Tree.checkToFrom_close_eq box12107_7_gram6_run (by decide +kernel)

private def box12107_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram5_right.bind (run row12107Orientation.signs 18 0x312021b992b6b2969271216072306130631063846084708140318640431087948694b184))).map Grid.toRows)
private def box12107_7_gram7_run0 : Option (Grid 12) := box12107_7_gram7_run0Rows.map Grid.ofRows
private theorem box12107_7_gram7_run0_eq : (box12107_7_gram5_right.bind (run row12107Orientation.signs 18 0x312021b992b6b2969271216072306130631063846084708140318640431087948694b184)) = box12107_7_gram7_run0 := by decide +kernel

private theorem box12107_7_gram7_run : box12107_7_gram5_right.bind (run row12107Orientation.signs 18 0x312021b992b6b2969271216072306130631063846084708140318640431087948694b184) = box12107_7_gram7_run0 :=
  box12107_7_gram7_run0_eq

def box12107_7_gram7 : Tree 12 := .close 18 0x312021b992b6b2969271216072306130631063846084708140318640431087948694b184
private theorem box12107_7_gram7_checked : box12107_7_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram7_run (by decide +kernel)

def box12107_7_gram5 : Tree 12 := .split 12 0x403161a443916120a197869481949174a96474ba64b9a9b4 4 8 (97701466090316) box12107_7_gram6 box12107_7_gram7
private theorem box12107_7_gram5_checked : box12107_7_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_7_gram5_run box12107_7_gram5_left_eq box12107_7_gram5_right_eq box12107_7_gram6_checked box12107_7_gram7_checked

private def box12107_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram4_right.bind (run row12107Orientation.signs 13 0x7641612061b921b876b48194917482b1b18074ba64b9b184b084))).map Grid.toRows)
private def box12107_7_gram8_run0 : Option (Grid 12) := box12107_7_gram8_run0Rows.map Grid.ofRows
private theorem box12107_7_gram8_run0_eq : (box12107_7_gram4_right.bind (run row12107Orientation.signs 13 0x7641612061b921b876b48194917482b1b18074ba64b9b184b084)) = box12107_7_gram8_run0 := by decide +kernel

private theorem box12107_7_gram8_run : box12107_7_gram4_right.bind (run row12107Orientation.signs 13 0x7641612061b921b876b48194917482b1b18074ba64b9b184b084) = box12107_7_gram8_run0 :=
  box12107_7_gram8_run0_eq

def box12107_7_gram8 : Tree 12 := .close 13 0x7641612061b921b876b48194917482b1b18074ba64b9b184b084
private theorem box12107_7_gram8_checked : box12107_7_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram8_run (by decide +kernel)

def box12107_7_gram4 : Tree 12 := .split 1 0x6084 4 11 (-168828042452821) box12107_7_gram5 box12107_7_gram8
private theorem box12107_7_gram4_checked : box12107_7_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_7_gram4_run box12107_7_gram4_left_eq box12107_7_gram4_right_eq box12107_7_gram5_checked box12107_7_gram8_checked

def box12107_7_gram2 : Tree 12 := .split 3 0x8194917474ba 4 8 (76862125986538) box12107_7_gram3 box12107_7_gram4
private theorem box12107_7_gram2_checked : box12107_7_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_7_gram2_run box12107_7_gram2_left_eq box12107_7_gram2_right_eq box12107_7_gram3_checked box12107_7_gram4_checked

private def box12107_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram1_right.bind (run row12107Orientation.signs 9 0x923121303210219792b69174b23074bab084))).map Grid.toRows)
private def box12107_7_gram9_run0 : Option (Grid 12) := box12107_7_gram9_run0Rows.map Grid.ofRows
private theorem box12107_7_gram9_run0_eq : (box12107_7_gram1_right.bind (run row12107Orientation.signs 9 0x923121303210219792b69174b23074bab084)) = box12107_7_gram9_run0 := by decide +kernel

private theorem box12107_7_gram9_run : box12107_7_gram1_right.bind (run row12107Orientation.signs 9 0x923121303210219792b69174b23074bab084) = box12107_7_gram9_run0 :=
  box12107_7_gram9_run0_eq

def box12107_7_gram9 : Tree 12 := .close 9 0x923121303210219792b69174b23074bab084
private theorem box12107_7_gram9_checked : box12107_7_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram9_run (by decide +kernel)

def box12107_7_gram1 : Tree 12 := .split 16 0x9341b480b0844031431040314310403172304310849170814031431081944031 4 11 (-130912714511665) box12107_7_gram2 box12107_7_gram9
private theorem box12107_7_gram1_checked : box12107_7_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_7_gram1_run box12107_7_gram1_left_eq box12107_7_gram1_right_eq box12107_7_gram2_checked box12107_7_gram9_checked

private def box12107_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8))).map Grid.toRows)
private def box12107_7_gram10_run0 : Option (Grid 12) := box12107_7_gram10_run0Rows.map Grid.ofRows
private theorem box12107_7_gram10_run0_eq : (box12107_7_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8)) = box12107_7_gram10_run0 := by decide +kernel

private theorem box12107_7_gram10_run : box12107_7_gram0_right.bind (run row12107Orientation.signs 7 0x431040314310403143104031b4a8) = box12107_7_gram10_run0 :=
  box12107_7_gram10_run0_eq

private def box12107_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram10_run0 0 0 4 11 (-142334337184166) false).map Grid.toRows)
private def box12107_7_gram10_left : Option (Grid 12) := box12107_7_gram10_leftRows.map Grid.ofRows
private theorem box12107_7_gram10_left_eq : splitChild? row12107Orientation.signs box12107_7_gram10_run0 0 0 4 11 (-142334337184166) false = box12107_7_gram10_left := by decide +kernel

private def box12107_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram10_run0 0 0 4 11 (-142334337184166) true).map Grid.toRows)
private def box12107_7_gram10_right : Option (Grid 12) := box12107_7_gram10_rightRows.map Grid.ofRows
private theorem box12107_7_gram10_right_eq : splitChild? row12107Orientation.signs box12107_7_gram10_run0 0 0 4 11 (-142334337184166) true = box12107_7_gram10_right := by decide +kernel

private def box12107_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram10_left.bind (run row12107Orientation.signs 6 0x403143914296917474ba64b9))).map Grid.toRows)
private def box12107_7_gram11_run0 : Option (Grid 12) := box12107_7_gram11_run0Rows.map Grid.ofRows
private theorem box12107_7_gram11_run0_eq : (box12107_7_gram10_left.bind (run row12107Orientation.signs 6 0x403143914296917474ba64b9)) = box12107_7_gram11_run0 := by decide +kernel

private theorem box12107_7_gram11_run : box12107_7_gram10_left.bind (run row12107Orientation.signs 6 0x403143914296917474ba64b9) = box12107_7_gram11_run0 :=
  box12107_7_gram11_run0_eq

private def box12107_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram11_run0 0 0 4 8 (162642088294035) false).map Grid.toRows)
private def box12107_7_gram11_left : Option (Grid 12) := box12107_7_gram11_leftRows.map Grid.ofRows
private theorem box12107_7_gram11_left_eq : splitChild? row12107Orientation.signs box12107_7_gram11_run0 0 0 4 8 (162642088294035) false = box12107_7_gram11_left := by decide +kernel

private def box12107_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram11_run0 0 0 4 8 (162642088294035) true).map Grid.toRows)
private def box12107_7_gram11_right : Option (Grid 12) := box12107_7_gram11_rightRows.map Grid.ofRows
private theorem box12107_7_gram11_right_eq : splitChild? row12107Orientation.signs box12107_7_gram11_run0 0 0 4 8 (162642088294035) true = box12107_7_gram11_right := by decide +kernel

private theorem box12107_7_gram12_run : box12107_7_gram11_left.bind (run row12107Orientation.signs 0 0x0) = box12107_7_gram11_left :=
  run_from_zero row12107Orientation.signs 0 box12107_7_gram11_left

private def box12107_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram11_left 0 0 4 11 (-174538853789071) false).map Grid.toRows)
private def box12107_7_gram12_left : Option (Grid 12) := box12107_7_gram12_leftRows.map Grid.ofRows
private theorem box12107_7_gram12_left_eq : splitChild? row12107Orientation.signs box12107_7_gram11_left 0 0 4 11 (-174538853789071) false = box12107_7_gram12_left := by decide +kernel

private def box12107_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram11_left 0 0 4 11 (-174538853789071) true).map Grid.toRows)
private def box12107_7_gram12_right : Option (Grid 12) := box12107_7_gram12_rightRows.map Grid.ofRows
private theorem box12107_7_gram12_right_eq : splitChild? row12107Orientation.signs box12107_7_gram11_left 0 0 4 11 (-174538853789071) true = box12107_7_gram12_right := by decide +kernel

private def box12107_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram12_left.bind (run row12107Orientation.signs 13 0x60a44031b1a461a44391a041a1979174a074a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_7_gram13_run0 : Option (Grid 12) := box12107_7_gram13_run0Rows.map Grid.ofRows
private theorem box12107_7_gram13_run0_eq : (box12107_7_gram12_left.bind (run row12107Orientation.signs 13 0x60a44031b1a461a44391a041a1979174a074a96474ba64b9a9b4)) = box12107_7_gram13_run0 := by decide +kernel

private theorem box12107_7_gram13_run : box12107_7_gram12_left.bind (run row12107Orientation.signs 13 0x60a44031b1a461a44391a041a1979174a074a96474ba64b9a9b4) = box12107_7_gram13_run0 :=
  box12107_7_gram13_run0_eq

private def box12107_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram13_run0 0 0 4 8 (140591447244065) false).map Grid.toRows)
private def box12107_7_gram13_left : Option (Grid 12) := box12107_7_gram13_leftRows.map Grid.ofRows
private theorem box12107_7_gram13_left_eq : splitChild? row12107Orientation.signs box12107_7_gram13_run0 0 0 4 8 (140591447244065) false = box12107_7_gram13_left := by decide +kernel

private def box12107_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram13_run0 0 0 4 8 (140591447244065) true).map Grid.toRows)
private def box12107_7_gram13_right : Option (Grid 12) := box12107_7_gram13_rightRows.map Grid.ofRows
private theorem box12107_7_gram13_right_eq : splitChild? row12107Orientation.signs box12107_7_gram13_run0 0 0 4 8 (140591447244065) true = box12107_7_gram13_right := by decide +kernel

private def box12107_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram13_left.bind (run row12107Orientation.signs 6 0x612021b992b6b28686948640))).map Grid.toRows)
private def box12107_7_gram14_run0 : Option (Grid 12) := box12107_7_gram14_run0Rows.map Grid.ofRows
private theorem box12107_7_gram14_run0_eq : (box12107_7_gram13_left.bind (run row12107Orientation.signs 6 0x612021b992b6b28686948640)) = box12107_7_gram14_run0 := by decide +kernel

private theorem box12107_7_gram14_run : box12107_7_gram13_left.bind (run row12107Orientation.signs 6 0x612021b992b6b28686948640) = box12107_7_gram14_run0 :=
  box12107_7_gram14_run0_eq

def box12107_7_gram14 : Tree 12 := .close 6 0x612021b992b6b28686948640
private theorem box12107_7_gram14_checked : box12107_7_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box12107_7_gram14_run (by decide +kernel)

private def box12107_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram13_right.bind (run row12107Orientation.signs 9 0x903160a4938440314310a0b8b08440314310))).map Grid.toRows)
private def box12107_7_gram15_run0 : Option (Grid 12) := box12107_7_gram15_run0Rows.map Grid.ofRows
private theorem box12107_7_gram15_run0_eq : (box12107_7_gram13_right.bind (run row12107Orientation.signs 9 0x903160a4938440314310a0b8b08440314310)) = box12107_7_gram15_run0 := by decide +kernel

private theorem box12107_7_gram15_run : box12107_7_gram13_right.bind (run row12107Orientation.signs 9 0x903160a4938440314310a0b8b08440314310) = box12107_7_gram15_run0 :=
  box12107_7_gram15_run0_eq

private def box12107_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram15_run0 0 0 4 11 (-190641112091524) false).map Grid.toRows)
private def box12107_7_gram15_left : Option (Grid 12) := box12107_7_gram15_leftRows.map Grid.ofRows
private theorem box12107_7_gram15_left_eq : splitChild? row12107Orientation.signs box12107_7_gram15_run0 0 0 4 11 (-190641112091524) false = box12107_7_gram15_left := by decide +kernel

private def box12107_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram15_run0 0 0 4 11 (-190641112091524) true).map Grid.toRows)
private def box12107_7_gram15_right : Option (Grid 12) := box12107_7_gram15_rightRows.map Grid.ofRows
private theorem box12107_7_gram15_right_eq : splitChild? row12107Orientation.signs box12107_7_gram15_run0 0 0 4 11 (-190641112091524) true = box12107_7_gram15_right := by decide +kernel

private def box12107_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram15_left.bind (run row12107Orientation.signs 7 0x408686946084864064b986b4b894))).map Grid.toRows)
private def box12107_7_gram16_run0 : Option (Grid 12) := box12107_7_gram16_run0Rows.map Grid.ofRows
private theorem box12107_7_gram16_run0_eq : (box12107_7_gram15_left.bind (run row12107Orientation.signs 7 0x408686946084864064b986b4b894)) = box12107_7_gram16_run0 := by decide +kernel

private theorem box12107_7_gram16_run : box12107_7_gram15_left.bind (run row12107Orientation.signs 7 0x408686946084864064b986b4b894) = box12107_7_gram16_run0 :=
  box12107_7_gram16_run0_eq

def box12107_7_gram16 : Tree 12 := .close 7 0x408686946084864064b986b4b894
private theorem box12107_7_gram16_checked : box12107_7_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box12107_7_gram16_run (by decide +kernel)

private def box12107_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram15_right.bind (run row12107Orientation.signs 19 0x40a6a096a086a6b460a48694a074a8647064a04174ba64b976a9a197a9b497b4a6b486b476b4))).map Grid.toRows)
private def box12107_7_gram17_run0 : Option (Grid 12) := box12107_7_gram17_run0Rows.map Grid.ofRows
private theorem box12107_7_gram17_run0_eq : (box12107_7_gram15_right.bind (run row12107Orientation.signs 19 0x40a6a096a086a6b460a48694a074a8647064a04174ba64b976a9a197a9b497b4a6b486b476b4)) = box12107_7_gram17_run0 := by decide +kernel

private theorem box12107_7_gram17_run : box12107_7_gram15_right.bind (run row12107Orientation.signs 19 0x40a6a096a086a6b460a48694a074a8647064a04174ba64b976a9a197a9b497b4a6b486b476b4) = box12107_7_gram17_run0 :=
  box12107_7_gram17_run0_eq

def box12107_7_gram17 : Tree 12 := .close 19 0x40a6a096a086a6b460a48694a074a8647064a04174ba64b976a9a197a9b497b4a6b486b476b4
private theorem box12107_7_gram17_checked : box12107_7_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram17_run (by decide +kernel)

def box12107_7_gram15 : Tree 12 := .split 9 0x903160a4938440314310a0b8b08440314310 4 11 (-190641112091524) box12107_7_gram16 box12107_7_gram17
private theorem box12107_7_gram15_checked : box12107_7_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box12107_7_gram15_run box12107_7_gram15_left_eq box12107_7_gram15_right_eq box12107_7_gram16_checked box12107_7_gram17_checked

def box12107_7_gram13 : Tree 12 := .split 13 0x60a44031b1a461a44391a041a1979174a074a96474ba64b9a9b4 4 8 (140591447244065) box12107_7_gram14 box12107_7_gram15
private theorem box12107_7_gram13_checked : box12107_7_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box12107_7_gram13_run box12107_7_gram13_left_eq box12107_7_gram13_right_eq box12107_7_gram14_checked box12107_7_gram15_checked

private def box12107_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram12_right.bind (run row12107Orientation.signs 26 0xa09660746072729190314031723090b69174a074607470644391934197ba76b4769460849174a964a04174ba64b9a197a9b4b084))).map Grid.toRows)
private def box12107_7_gram18_run0 : Option (Grid 12) := box12107_7_gram18_run0Rows.map Grid.ofRows
private theorem box12107_7_gram18_run0_eq : (box12107_7_gram12_right.bind (run row12107Orientation.signs 26 0xa09660746072729190314031723090b69174a074607470644391934197ba76b4769460849174a964a04174ba64b9a197a9b4b084)) = box12107_7_gram18_run0 := by decide +kernel

private theorem box12107_7_gram18_run : box12107_7_gram12_right.bind (run row12107Orientation.signs 26 0xa09660746072729190314031723090b69174a074607470644391934197ba76b4769460849174a964a04174ba64b9a197a9b4b084) = box12107_7_gram18_run0 :=
  box12107_7_gram18_run0_eq

def box12107_7_gram18 : Tree 12 := .close 26 0xa09660746072729190314031723090b69174a074607470644391934197ba76b4769460849174a964a04174ba64b9a197a9b4b084
private theorem box12107_7_gram18_checked : box12107_7_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram18_run (by decide +kernel)

def box12107_7_gram12 : Tree 12 := .split 0 0x0 4 11 (-174538853789071) box12107_7_gram13 box12107_7_gram18
private theorem box12107_7_gram12_checked : box12107_7_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram11_left = true :=
  Tree.checkToFrom_split_eq box12107_7_gram12_run box12107_7_gram12_left_eq box12107_7_gram12_right_eq box12107_7_gram13_checked box12107_7_gram18_checked

private def box12107_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram11_right.bind (run row12107Orientation.signs 17 0x725475a8421087ba54a8a8644031431086a4a8644031431086a48794a86440314310))).map Grid.toRows)
private def box12107_7_gram19_run0 : Option (Grid 12) := box12107_7_gram19_run0Rows.map Grid.ofRows
private theorem box12107_7_gram19_run0_eq : (box12107_7_gram11_right.bind (run row12107Orientation.signs 17 0x725475a8421087ba54a8a8644031431086a4a8644031431086a48794a86440314310)) = box12107_7_gram19_run0 := by decide +kernel

private theorem box12107_7_gram19_run : box12107_7_gram11_right.bind (run row12107Orientation.signs 17 0x725475a8421087ba54a8a8644031431086a4a8644031431086a48794a86440314310) = box12107_7_gram19_run0 :=
  box12107_7_gram19_run0_eq

private def box12107_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram19_run0 0 0 4 11 (-174538853789071) false).map Grid.toRows)
private def box12107_7_gram19_left : Option (Grid 12) := box12107_7_gram19_leftRows.map Grid.ofRows
private theorem box12107_7_gram19_left_eq : splitChild? row12107Orientation.signs box12107_7_gram19_run0 0 0 4 11 (-174538853789071) false = box12107_7_gram19_left := by decide +kernel

private def box12107_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_7_gram19_run0 0 0 4 11 (-174538853789071) true).map Grid.toRows)
private def box12107_7_gram19_right : Option (Grid 12) := box12107_7_gram19_rightRows.map Grid.ofRows
private theorem box12107_7_gram19_right_eq : splitChild? row12107Orientation.signs box12107_7_gram19_run0 0 0 4 11 (-174538853789071) true = box12107_7_gram19_right := by decide +kernel

private def box12107_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram19_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_7_gram20_run0 : Option (Grid 12) := box12107_7_gram20_run0Rows.map Grid.ofRows
private theorem box12107_7_gram20_run0_eq : (box12107_7_gram19_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4)) = box12107_7_gram20_run0 := by decide +kernel

private theorem box12107_7_gram20_run : box12107_7_gram19_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4) = box12107_7_gram20_run0 :=
  box12107_7_gram20_run0_eq

def box12107_7_gram20 : Tree 12 := .close 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4
private theorem box12107_7_gram20_checked : box12107_7_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram19_left = true :=
  Tree.checkToFrom_close_eq box12107_7_gram20_run (by decide +kernel)

private def box12107_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram19_right.bind (run row12107Orientation.signs 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9))).map Grid.toRows)
private def box12107_7_gram21_run0 : Option (Grid 12) := box12107_7_gram21_run0Rows.map Grid.ofRows
private theorem box12107_7_gram21_run0_eq : (box12107_7_gram19_right.bind (run row12107Orientation.signs 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9)) = box12107_7_gram21_run0 := by decide +kernel

private theorem box12107_7_gram21_run : box12107_7_gram19_right.bind (run row12107Orientation.signs 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9) = box12107_7_gram21_run0 :=
  box12107_7_gram21_run0_eq

def box12107_7_gram21 : Tree 12 := .close 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9
private theorem box12107_7_gram21_checked : box12107_7_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram21_run (by decide +kernel)

def box12107_7_gram19 : Tree 12 := .split 17 0x725475a8421087ba54a8a8644031431086a4a8644031431086a48794a86440314310 4 11 (-174538853789071) box12107_7_gram20 box12107_7_gram21
private theorem box12107_7_gram19_checked : box12107_7_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram11_right = true :=
  Tree.checkToFrom_split_eq box12107_7_gram19_run box12107_7_gram19_left_eq box12107_7_gram19_right_eq box12107_7_gram20_checked box12107_7_gram21_checked

def box12107_7_gram11 : Tree 12 := .split 6 0x403143914296917474ba64b9 4 8 (162642088294035) box12107_7_gram12 box12107_7_gram19
private theorem box12107_7_gram11_checked : box12107_7_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box12107_7_gram11_run box12107_7_gram11_left_eq box12107_7_gram11_right_eq box12107_7_gram12_checked box12107_7_gram19_checked

private def box12107_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_7_gram10_right.bind (run row12107Orientation.signs 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba))).map Grid.toRows)
private def box12107_7_gram22_run0 : Option (Grid 12) := box12107_7_gram22_run0Rows.map Grid.ofRows
private theorem box12107_7_gram22_run0_eq : (box12107_7_gram10_right.bind (run row12107Orientation.signs 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba)) = box12107_7_gram22_run0 := by decide +kernel

private theorem box12107_7_gram22_run : box12107_7_gram10_right.bind (run row12107Orientation.signs 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba) = box12107_7_gram22_run0 :=
  box12107_7_gram22_run0_eq

def box12107_7_gram22 : Tree 12 := .close 15 0x932121303210219792b672b69341b2304310b08440314391917484ba74ba
private theorem box12107_7_gram22_checked : box12107_7_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box12107_7_gram22_run (by decide +kernel)

def box12107_7_gram10 : Tree 12 := .split 7 0x431040314310403143104031b4a8 4 11 (-142334337184166) box12107_7_gram11 box12107_7_gram22
private theorem box12107_7_gram10_checked : box12107_7_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_7_gram10_run box12107_7_gram10_left_eq box12107_7_gram10_right_eq box12107_7_gram11_checked box12107_7_gram22_checked

def box12107_7_gram0 : Tree 12 := .split 25 0x21303210b3a792b6b29621303210a3b7b3a792b6b29621303210a3b7b3a792b6b29643912130321092b6b29661949174b083 4 8 (118540806194095) box12107_7_gram1 box12107_7_gram10
private theorem box12107_7_gram0_checked : box12107_7_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_7_start = true :=
  Tree.checkToFrom_split_eq box12107_7_gram0_run box12107_7_gram0_left_eq box12107_7_gram0_right_eq box12107_7_gram1_checked box12107_7_gram10_checked

def box12107_7 : CoherenceTree 12 := .box box12107_7_gram0

theorem box12107_7_checked : box12107_7.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box12107_7_gram0)
    box12107_7_start_eq box12107_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
