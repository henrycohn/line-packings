module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part86.Row22836Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22836 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22836_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22836Pattern row22836Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box22836_4_start : Option (Grid 12) := box22836_4_startRows.map Grid.ofRows
private theorem box22836_4_start_eq : (some (angleStart row22836Pattern row22836Cuts (206743370393976, 207112806300908))) = box22836_4_start := by decide +kernel

private def box22836_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_start.bind (run row22836Orientation.signs 9 0x21303210215332102153b175a06254817351))).map Grid.toRows)
private def box22836_4_gram0_run0 : Option (Grid 12) := box22836_4_gram0_run0Rows.map Grid.ofRows
private theorem box22836_4_gram0_run0_eq : (box22836_4_start.bind (run row22836Orientation.signs 9 0x21303210215332102153b175a06254817351)) = box22836_4_gram0_run0 := by decide +kernel

private theorem box22836_4_gram0_run : box22836_4_start.bind (run row22836Orientation.signs 9 0x21303210215332102153b175a06254817351) = box22836_4_gram0_run0 :=
  box22836_4_gram0_run0_eq

private def box22836_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram0_run0 0 0 3 4 (134871858892640) false).map Grid.toRows)
private def box22836_4_gram0_left : Option (Grid 12) := box22836_4_gram0_leftRows.map Grid.ofRows
private theorem box22836_4_gram0_left_eq : splitChild? row22836Orientation.signs box22836_4_gram0_run0 0 0 3 4 (134871858892640) false = box22836_4_gram0_left := by decide +kernel

private def box22836_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram0_run0 0 0 3 4 (134871858892640) true).map Grid.toRows)
private def box22836_4_gram0_right : Option (Grid 12) := box22836_4_gram0_rightRows.map Grid.ofRows
private theorem box22836_4_gram0_right_eq : splitChild? row22836Orientation.signs box22836_4_gram0_run0 0 0 3 4 (134871858892640) true = box22836_4_gram0_right := by decide +kernel

private def box22836_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram0_left.bind (run row22836Orientation.signs 23 0xa3b8b3a821303210a3b8b3a8b375739497642153649021303210a3b876a440316490213032104385215353415431))).map Grid.toRows)
private def box22836_4_gram1_run0 : Option (Grid 12) := box22836_4_gram1_run0Rows.map Grid.ofRows
private theorem box22836_4_gram1_run0_eq : (box22836_4_gram0_left.bind (run row22836Orientation.signs 23 0xa3b8b3a821303210a3b8b3a8b375739497642153649021303210a3b876a440316490213032104385215353415431)) = box22836_4_gram1_run0 := by decide +kernel

private theorem box22836_4_gram1_run : box22836_4_gram0_left.bind (run row22836Orientation.signs 23 0xa3b8b3a821303210a3b8b3a8b375739497642153649021303210a3b876a440316490213032104385215353415431) = box22836_4_gram1_run0 :=
  box22836_4_gram1_run0_eq

private def box22836_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram1_run0 0 0 3 10 (-72284025574454) false).map Grid.toRows)
private def box22836_4_gram1_left : Option (Grid 12) := box22836_4_gram1_leftRows.map Grid.ofRows
private theorem box22836_4_gram1_left_eq : splitChild? row22836Orientation.signs box22836_4_gram1_run0 0 0 3 10 (-72284025574454) false = box22836_4_gram1_left := by decide +kernel

private def box22836_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram1_run0 0 0 3 10 (-72284025574454) true).map Grid.toRows)
private def box22836_4_gram1_right : Option (Grid 12) := box22836_4_gram1_rightRows.map Grid.ofRows
private theorem box22836_4_gram1_right_eq : splitChild? row22836Orientation.signs box22836_4_gram1_run0 0 0 3 10 (-72284025574454) true = box22836_4_gram1_right := by decide +kernel

private def box22836_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram1_left.bind (run row22836Orientation.signs 11 0x62b5b27575b365b3b753b253654363a9a3b8b3a873a8))).map Grid.toRows)
private def box22836_4_gram2_run0 : Option (Grid 12) := box22836_4_gram2_run0Rows.map Grid.ofRows
private theorem box22836_4_gram2_run0_eq : (box22836_4_gram1_left.bind (run row22836Orientation.signs 11 0x62b5b27575b365b3b753b253654363a9a3b8b3a873a8)) = box22836_4_gram2_run0 := by decide +kernel

private theorem box22836_4_gram2_run : box22836_4_gram1_left.bind (run row22836Orientation.signs 11 0x62b5b27575b365b3b753b253654363a9a3b8b3a873a8) = box22836_4_gram2_run0 :=
  box22836_4_gram2_run0_eq

def box22836_4_gram2 : Tree 12 := .close 11 0x62b5b27575b365b3b753b253654363a9a3b8b3a873a8
private theorem box22836_4_gram2_checked : box22836_4_gram2.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box22836_4_gram2_run (by decide +kernel)

private def box22836_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram1_right.bind (run row22836Orientation.signs 3 0x63a9b3a83210))).map Grid.toRows)
private def box22836_4_gram3_run0 : Option (Grid 12) := box22836_4_gram3_run0Rows.map Grid.ofRows
private theorem box22836_4_gram3_run0_eq : (box22836_4_gram1_right.bind (run row22836Orientation.signs 3 0x63a9b3a83210)) = box22836_4_gram3_run0 := by decide +kernel

private theorem box22836_4_gram3_run : box22836_4_gram1_right.bind (run row22836Orientation.signs 3 0x63a9b3a83210) = box22836_4_gram3_run0 :=
  box22836_4_gram3_run0_eq

private def box22836_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram3_run0 0 0 3 4 (101809322818314) false).map Grid.toRows)
private def box22836_4_gram3_left : Option (Grid 12) := box22836_4_gram3_leftRows.map Grid.ofRows
private theorem box22836_4_gram3_left_eq : splitChild? row22836Orientation.signs box22836_4_gram3_run0 0 0 3 4 (101809322818314) false = box22836_4_gram3_left := by decide +kernel

private def box22836_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram3_run0 0 0 3 4 (101809322818314) true).map Grid.toRows)
private def box22836_4_gram3_right : Option (Grid 12) := box22836_4_gram3_rightRows.map Grid.ofRows
private theorem box22836_4_gram3_right_eq : splitChild? row22836Orientation.signs box22836_4_gram3_run0 0 0 3 4 (101809322818314) true = box22836_4_gram3_right := by decide +kernel

private def box22836_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram3_left.bind (run row22836Orientation.signs 1 0x5483))).map Grid.toRows)
private def box22836_4_gram4_run0 : Option (Grid 12) := box22836_4_gram4_run0Rows.map Grid.ofRows
private theorem box22836_4_gram4_run0_eq : (box22836_4_gram3_left.bind (run row22836Orientation.signs 1 0x5483)) = box22836_4_gram4_run0 := by decide +kernel

private theorem box22836_4_gram4_run : box22836_4_gram3_left.bind (run row22836Orientation.signs 1 0x5483) = box22836_4_gram4_run0 :=
  box22836_4_gram4_run0_eq

def box22836_4_gram4 : Tree 12 := .close 1 0x5483
private theorem box22836_4_gram4_checked : box22836_4_gram4.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box22836_4_gram4_run (by decide +kernel)

private def box22836_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram3_right.bind (run row22836Orientation.signs 8 0x6340b37573949764a064649091434031))).map Grid.toRows)
private def box22836_4_gram5_run0 : Option (Grid 12) := box22836_4_gram5_run0Rows.map Grid.ofRows
private theorem box22836_4_gram5_run0_eq : (box22836_4_gram3_right.bind (run row22836Orientation.signs 8 0x6340b37573949764a064649091434031)) = box22836_4_gram5_run0 := by decide +kernel

private theorem box22836_4_gram5_run : box22836_4_gram3_right.bind (run row22836Orientation.signs 8 0x6340b37573949764a064649091434031) = box22836_4_gram5_run0 :=
  box22836_4_gram5_run0_eq

private def box22836_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram5_run0 0 0 3 10 (-47257529986273) false).map Grid.toRows)
private def box22836_4_gram5_left : Option (Grid 12) := box22836_4_gram5_leftRows.map Grid.ofRows
private theorem box22836_4_gram5_left_eq : splitChild? row22836Orientation.signs box22836_4_gram5_run0 0 0 3 10 (-47257529986273) false = box22836_4_gram5_left := by decide +kernel

private def box22836_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram5_run0 0 0 3 10 (-47257529986273) true).map Grid.toRows)
private def box22836_4_gram5_right : Option (Grid 12) := box22836_4_gram5_rightRows.map Grid.ofRows
private theorem box22836_4_gram5_right_eq : splitChild? row22836Orientation.signs box22836_4_gram5_run0 0 0 3 10 (-47257529986273) true = box22836_4_gram5_right := by decide +kernel

private def box22836_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram5_left.bind (run row22836Orientation.signs 13 0xa194a154a9b3a5b3a1b391b3b9a3b193a193b96363a9a3b8b3a8))).map Grid.toRows)
private def box22836_4_gram6_run0 : Option (Grid 12) := box22836_4_gram6_run0Rows.map Grid.ofRows
private theorem box22836_4_gram6_run0_eq : (box22836_4_gram5_left.bind (run row22836Orientation.signs 13 0xa194a154a9b3a5b3a1b391b3b9a3b193a193b96363a9a3b8b3a8)) = box22836_4_gram6_run0 := by decide +kernel

private theorem box22836_4_gram6_run : box22836_4_gram5_left.bind (run row22836Orientation.signs 13 0xa194a154a9b3a5b3a1b391b3b9a3b193a193b96363a9a3b8b3a8) = box22836_4_gram6_run0 :=
  box22836_4_gram6_run0_eq

def box22836_4_gram6 : Tree 12 := .close 13 0xa194a154a9b3a5b3a1b391b3b9a3b193a193b96363a9a3b8b3a8
private theorem box22836_4_gram6_checked : box22836_4_gram6.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box22836_4_gram6_run (by decide +kernel)

private def box22836_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram5_right.bind (run row22836Orientation.signs 10 0x32a7a3b673b5b37573a463a464a3a273a643a230))).map Grid.toRows)
private def box22836_4_gram7_run0 : Option (Grid 12) := box22836_4_gram7_run0Rows.map Grid.ofRows
private theorem box22836_4_gram7_run0_eq : (box22836_4_gram5_right.bind (run row22836Orientation.signs 10 0x32a7a3b673b5b37573a463a464a3a273a643a230)) = box22836_4_gram7_run0 := by decide +kernel

private theorem box22836_4_gram7_run : box22836_4_gram5_right.bind (run row22836Orientation.signs 10 0x32a7a3b673b5b37573a463a464a3a273a643a230) = box22836_4_gram7_run0 :=
  box22836_4_gram7_run0_eq

def box22836_4_gram7 : Tree 12 := .close 10 0x32a7a3b673b5b37573a463a464a3a273a643a230
private theorem box22836_4_gram7_checked : box22836_4_gram7.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box22836_4_gram7_run (by decide +kernel)

def box22836_4_gram5 : Tree 12 := .split 8 0x6340b37573949764a064649091434031 3 10 (-47257529986273) box22836_4_gram6 box22836_4_gram7
private theorem box22836_4_gram5_checked : box22836_4_gram5.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box22836_4_gram5_run box22836_4_gram5_left_eq box22836_4_gram5_right_eq box22836_4_gram6_checked box22836_4_gram7_checked

def box22836_4_gram3 : Tree 12 := .split 3 0x63a9b3a83210 3 4 (101809322818314) box22836_4_gram4 box22836_4_gram5
private theorem box22836_4_gram3_checked : box22836_4_gram3.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box22836_4_gram3_run box22836_4_gram3_left_eq box22836_4_gram3_right_eq box22836_4_gram4_checked box22836_4_gram5_checked

def box22836_4_gram1 : Tree 12 := .split 23 0xa3b8b3a821303210a3b8b3a8b375739497642153649021303210a3b876a440316490213032104385215353415431 3 10 (-72284025574454) box22836_4_gram2 box22836_4_gram3
private theorem box22836_4_gram1_checked : box22836_4_gram1.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box22836_4_gram1_run box22836_4_gram1_left_eq box22836_4_gram1_right_eq box22836_4_gram2_checked box22836_4_gram3_checked

private def box22836_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram0_right.bind (run row22836Orientation.signs 32 0x42a7a27442a7a27442a7a27442a7a274423150212130321042a7a2742153321042312130321042a7a2748253215342312130321042a7a27421532130321076a42153954142316490213032102153a341403121303210))).map Grid.toRows)
private def box22836_4_gram8_run0 : Option (Grid 12) := box22836_4_gram8_run0Rows.map Grid.ofRows
private theorem box22836_4_gram8_run0_eq : (box22836_4_gram0_right.bind (run row22836Orientation.signs 32 0x42a7a27442a7a27442a7a27442a7a274423150212130321042a7a2742153321042312130321042a7a2748253215342312130321042a7a27421532130321076a42153954142316490213032102153a341403121303210)) = box22836_4_gram8_run0 := by decide +kernel

private def box22836_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram8_run0.bind (run row22836Orientation.signs 11 0x42a7a27442a7a27442a7a27442a7a274423150212130))).map Grid.toRows)
private def box22836_4_gram8_run32 : Option (Grid 12) := box22836_4_gram8_run32Rows.map Grid.ofRows
private theorem box22836_4_gram8_run32_eq : (box22836_4_gram8_run0.bind (run row22836Orientation.signs 11 0x42a7a27442a7a27442a7a27442a7a274423150212130)) = box22836_4_gram8_run32 := by decide +kernel

private theorem box22836_4_gram8_run : box22836_4_gram0_right.bind (run row22836Orientation.signs 43 0x42a7a27442a7a27442a7a27442a7a274423150212130321042a7a2742153321042312130321042a7a2748253215342312130321042a7a27421532130321076a42153954142316490213032102153a341403121303210) = box22836_4_gram8_run32 :=
  run_from_eq row22836Orientation.signs 32 11 0x42a7a27442a7a27442a7a27442a7a274423150212130321042a7a2742153321042312130321042a7a2748253215342312130321042a7a27421532130321076a42153954142316490213032102153a341403121303210 box22836_4_gram8_run0_eq (box22836_4_gram8_run32_eq)

private def box22836_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram8_run32 0 0 3 10 (-66408440328709) false).map Grid.toRows)
private def box22836_4_gram8_left : Option (Grid 12) := box22836_4_gram8_leftRows.map Grid.ofRows
private theorem box22836_4_gram8_left_eq : splitChild? row22836Orientation.signs box22836_4_gram8_run32 0 0 3 10 (-66408440328709) false = box22836_4_gram8_left := by decide +kernel

private def box22836_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram8_run32 0 0 3 10 (-66408440328709) true).map Grid.toRows)
private def box22836_4_gram8_right : Option (Grid 12) := box22836_4_gram8_rightRows.map Grid.ofRows
private theorem box22836_4_gram8_right_eq : splitChild? row22836Orientation.signs box22836_4_gram8_run32 0 0 3 10 (-66408440328709) true = box22836_4_gram8_right := by decide +kernel

private def box22836_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243))).map Grid.toRows)
private def box22836_4_gram9_run0 : Option (Grid 12) := box22836_4_gram9_run0Rows.map Grid.ofRows
private theorem box22836_4_gram9_run0_eq : (box22836_4_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243)) = box22836_4_gram9_run0 := by decide +kernel

private theorem box22836_4_gram9_run : box22836_4_gram8_left.bind (run row22836Orientation.signs 8 0xa274a2b3b253423143bab3a842a7a243) = box22836_4_gram9_run0 :=
  box22836_4_gram9_run0_eq

def box22836_4_gram9 : Tree 12 := .close 8 0xa274a2b3b253423143bab3a842a7a243
private theorem box22836_4_gram9_checked : box22836_4_gram9.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram8_left = true :=
  Tree.checkToFrom_close_eq box22836_4_gram9_run (by decide +kernel)

private def box22836_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram8_right.bind (run row22836Orientation.signs 5 0xa27442a7a27442a7a274))).map Grid.toRows)
private def box22836_4_gram10_run0 : Option (Grid 12) := box22836_4_gram10_run0Rows.map Grid.ofRows
private theorem box22836_4_gram10_run0_eq : (box22836_4_gram8_right.bind (run row22836Orientation.signs 5 0xa27442a7a27442a7a274)) = box22836_4_gram10_run0 := by decide +kernel

private theorem box22836_4_gram10_run : box22836_4_gram8_right.bind (run row22836Orientation.signs 5 0xa27442a7a27442a7a274) = box22836_4_gram10_run0 :=
  box22836_4_gram10_run0_eq

private def box22836_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram10_run0 0 0 3 4 (170992332596774) false).map Grid.toRows)
private def box22836_4_gram10_left : Option (Grid 12) := box22836_4_gram10_leftRows.map Grid.ofRows
private theorem box22836_4_gram10_left_eq : splitChild? row22836Orientation.signs box22836_4_gram10_run0 0 0 3 4 (170992332596774) false = box22836_4_gram10_left := by decide +kernel

private def box22836_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22836Orientation.signs box22836_4_gram10_run0 0 0 3 4 (170992332596774) true).map Grid.toRows)
private def box22836_4_gram10_right : Option (Grid 12) := box22836_4_gram10_rightRows.map Grid.ofRows
private theorem box22836_4_gram10_right_eq : splitChild? row22836Orientation.signs box22836_4_gram10_run0 0 0 3 4 (170992332596774) true = box22836_4_gram10_right := by decide +kernel

private def box22836_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram10_left.bind (run row22836Orientation.signs 22 0xa296a27676a4a974a6749764647297627642924042a776a4a274a2646472649042a776a4a274647242314031))).map Grid.toRows)
private def box22836_4_gram11_run0 : Option (Grid 12) := box22836_4_gram11_run0Rows.map Grid.ofRows
private theorem box22836_4_gram11_run0_eq : (box22836_4_gram10_left.bind (run row22836Orientation.signs 22 0xa296a27676a4a974a6749764647297627642924042a776a4a274a2646472649042a776a4a274647242314031)) = box22836_4_gram11_run0 := by decide +kernel

private theorem box22836_4_gram11_run : box22836_4_gram10_left.bind (run row22836Orientation.signs 22 0xa296a27676a4a974a6749764647297627642924042a776a4a274a2646472649042a776a4a274647242314031) = box22836_4_gram11_run0 :=
  box22836_4_gram11_run0_eq

def box22836_4_gram11 : Tree 12 := .close 22 0xa296a27676a4a974a6749764647297627642924042a776a4a274a2646472649042a776a4a274647242314031
private theorem box22836_4_gram11_checked : box22836_4_gram11.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box22836_4_gram11_run (by decide +kernel)

private def box22836_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram10_right.bind (run row22836Orientation.signs 32 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a471a47394a194a274976465a3a193918398439143a5325481438184316490a23082308130951063a9b3a842a7a394a27442a391839843a2439143a04380434031))).map Grid.toRows)
private def box22836_4_gram12_run0 : Option (Grid 12) := box22836_4_gram12_run0Rows.map Grid.ofRows
private theorem box22836_4_gram12_run0_eq : (box22836_4_gram10_right.bind (run row22836Orientation.signs 32 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a471a47394a194a274976465a3a193918398439143a5325481438184316490a23082308130951063a9b3a842a7a394a27442a391839843a2439143a04380434031)) = box22836_4_gram12_run0 := by decide +kernel

private def box22836_4_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram12_run0.bind (run row22836Orientation.signs 32 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a4))).map Grid.toRows)
private def box22836_4_gram12_run32 : Option (Grid 12) := box22836_4_gram12_run32Rows.map Grid.ofRows
private theorem box22836_4_gram12_run32_eq : (box22836_4_gram12_run0.bind (run row22836Orientation.signs 32 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a4)) = box22836_4_gram12_run32 := by decide +kernel

private def box22836_4_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22836_4_gram12_run32.bind (run row22836Orientation.signs 12 0x32a5a394a974a274a5b397539562756297427642a5326532))).map Grid.toRows)
private def box22836_4_gram12_run64 : Option (Grid 12) := box22836_4_gram12_run64Rows.map Grid.ofRows
private theorem box22836_4_gram12_run64_eq : (box22836_4_gram12_run32.bind (run row22836Orientation.signs 12 0x32a5a394a974a274a5b397539562756297427642a5326532)) = box22836_4_gram12_run64 := by decide +kernel

private theorem box22836_4_gram12_run : box22836_4_gram10_right.bind (run row22836Orientation.signs 76 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a471a47394a194a274976465a3a193918398439143a5325481438184316490a23082308130951063a9b3a842a7a394a27442a391839843a2439143a04380434031) = box22836_4_gram12_run64 :=
  run_from_eq row22836Orientation.signs 32 44 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a471a47394a194a274976465a3a193918398439143a5325481438184316490a23082308130951063a9b3a842a7a394a27442a391839843a2439143a04380434031 box22836_4_gram12_run0_eq (run_from_eq row22836Orientation.signs 32 12 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a4 box22836_4_gram12_run32_eq (box22836_4_gram12_run64_eq))

def box22836_4_gram12 : Tree 12 := .close 76 0x32a5a394a974a274a5b397539562756297427642a53265329581b37153419831423164909240a230813021307320321042a792a670942184a27497a36573b173a243a04380435462764242314031824042a7b17576a473a471a47394a194a274976465a3a193918398439143a5325481438184316490a23082308130951063a9b3a842a7a394a27442a391839843a2439143a04380434031
private theorem box22836_4_gram12_checked : box22836_4_gram12.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram10_right = true :=
  Tree.checkToFrom_close_eq box22836_4_gram12_run (by decide +kernel)

def box22836_4_gram10 : Tree 12 := .split 5 0xa27442a7a27442a7a274 3 4 (170992332596774) box22836_4_gram11 box22836_4_gram12
private theorem box22836_4_gram10_checked : box22836_4_gram10.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box22836_4_gram10_run box22836_4_gram10_left_eq box22836_4_gram10_right_eq box22836_4_gram11_checked box22836_4_gram12_checked

def box22836_4_gram8 : Tree 12 := .split 43 0x42a7a27442a7a27442a7a27442a7a274423150212130321042a7a2742153321042312130321042a7a2748253215342312130321042a7a27421532130321076a42153954142316490213032102153a341403121303210 3 10 (-66408440328709) box22836_4_gram9 box22836_4_gram10
private theorem box22836_4_gram8_checked : box22836_4_gram8.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box22836_4_gram8_run box22836_4_gram8_left_eq box22836_4_gram8_right_eq box22836_4_gram9_checked box22836_4_gram10_checked

def box22836_4_gram0 : Tree 12 := .split 9 0x21303210215332102153b175a06254817351 3 4 (134871858892640) box22836_4_gram1 box22836_4_gram8
private theorem box22836_4_gram0_checked : box22836_4_gram0.checkToFrom row22836Orientation.signs (fun _ => false) box22836_4_start = true :=
  Tree.checkToFrom_split_eq box22836_4_gram0_run box22836_4_gram0_left_eq box22836_4_gram0_right_eq box22836_4_gram1_checked box22836_4_gram8_checked

def box22836_4 : CoherenceTree 12 := .box box22836_4_gram0

theorem box22836_4_checked : box22836_4.withAngles row22836Pattern row22836Orientation.signs row22836Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22836Pattern) (s := row22836Orientation.signs) (cuts := row22836Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box22836_4_gram0)
    box22836_4_start_eq box22836_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
