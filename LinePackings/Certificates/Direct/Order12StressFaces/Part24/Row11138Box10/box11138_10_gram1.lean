module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Box10.Bounds

/-! # Gram checks for row 11138 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11138_10_gram1_run : box11138_10_gram0_left.bind (run row11138Orientation.signs 0 0x0) = box11138_10_gram0_left :=
  run_from_zero row11138Orientation.signs 0 box11138_10_gram0_left

private def box11138_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram0_left 0 0 3 4 (72210137996410) false).map Grid.toRows)
private def box11138_10_gram1_left : Option (Grid 12) := box11138_10_gram1_leftRows.map Grid.ofRows
private theorem box11138_10_gram1_left_eq : splitChild? row11138Orientation.signs box11138_10_gram0_left 0 0 3 4 (72210137996410) false = box11138_10_gram1_left := by decide +kernel

private def box11138_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram0_left 0 0 3 4 (72210137996410) true).map Grid.toRows)
private def box11138_10_gram1_right : Option (Grid 12) := box11138_10_gram1_rightRows.map Grid.ofRows
private theorem box11138_10_gram1_right_eq : splitChild? row11138Orientation.signs box11138_10_gram0_left 0 0 3 4 (72210137996410) true = box11138_10_gram1_right := by decide +kernel

private def box11138_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram1_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_10_gram2_run0 : Option (Grid 12) := box11138_10_gram2_run0Rows.map Grid.ofRows
private theorem box11138_10_gram2_run0_eq : (box11138_10_gram1_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_10_gram2_run0 := by decide +kernel

private theorem box11138_10_gram2_run : box11138_10_gram1_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_10_gram2_run0 :=
  box11138_10_gram2_run0_eq

private def box11138_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram2_run0 0 0 4 7 (-167964574620426) false).map Grid.toRows)
private def box11138_10_gram2_left : Option (Grid 12) := box11138_10_gram2_leftRows.map Grid.ofRows
private theorem box11138_10_gram2_left_eq : splitChild? row11138Orientation.signs box11138_10_gram2_run0 0 0 4 7 (-167964574620426) false = box11138_10_gram2_left := by decide +kernel

private def box11138_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram2_run0 0 0 4 7 (-167964574620426) true).map Grid.toRows)
private def box11138_10_gram2_right : Option (Grid 12) := box11138_10_gram2_rightRows.map Grid.ofRows
private theorem box11138_10_gram2_right_eq : splitChild? row11138Orientation.signs box11138_10_gram2_run0 0 0 4 7 (-167964574620426) true = box11138_10_gram2_right := by decide +kernel

private def box11138_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram2_left.bind (run row11138Orientation.signs 13 0x84a7a8618143a671437174617164847343a76194a674a1749174))).map Grid.toRows)
private def box11138_10_gram3_run0 : Option (Grid 12) := box11138_10_gram3_run0Rows.map Grid.ofRows
private theorem box11138_10_gram3_run0_eq : (box11138_10_gram2_left.bind (run row11138Orientation.signs 13 0x84a7a8618143a671437174617164847343a76194a674a1749174)) = box11138_10_gram3_run0 := by decide +kernel

private theorem box11138_10_gram3_run : box11138_10_gram2_left.bind (run row11138Orientation.signs 13 0x84a7a8618143a671437174617164847343a76194a674a1749174) = box11138_10_gram3_run0 :=
  box11138_10_gram3_run0_eq

private def box11138_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram3_run0 0 0 4 7 (-184933995961775) false).map Grid.toRows)
private def box11138_10_gram3_left : Option (Grid 12) := box11138_10_gram3_leftRows.map Grid.ofRows
private theorem box11138_10_gram3_left_eq : splitChild? row11138Orientation.signs box11138_10_gram3_run0 0 0 4 7 (-184933995961775) false = box11138_10_gram3_left := by decide +kernel

private def box11138_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram3_run0 0 0 4 7 (-184933995961775) true).map Grid.toRows)
private def box11138_10_gram3_right : Option (Grid 12) := box11138_10_gram3_rightRows.map Grid.ofRows
private theorem box11138_10_gram3_right_eq : splitChild? row11138Orientation.signs box11138_10_gram3_run0 0 0 4 7 (-184933995961775) true = box11138_10_gram3_right := by decide +kernel

private def box11138_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram3_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_10_gram4_run0 : Option (Grid 12) := box11138_10_gram4_run0Rows.map Grid.ofRows
private theorem box11138_10_gram4_run0_eq : (box11138_10_gram3_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_10_gram4_run0 := by decide +kernel

private theorem box11138_10_gram4_run : box11138_10_gram3_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_10_gram4_run0 :=
  box11138_10_gram4_run0_eq

def box11138_10_gram4 : Tree 12 := .close 1 0x7041
private theorem box11138_10_gram4_checked : box11138_10_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram4_run (by decide +kernel)

private def box11138_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram3_right.bind (run row11138Orientation.signs 32 0xb384b49393a7a387b384b493a871b384b493814393a7a387b3848473a871437184b9b39898a793a7a964a1648164716484b998a763a7a6976194a974a6749374a17491749764a843))).map Grid.toRows)
private def box11138_10_gram5_run0 : Option (Grid 12) := box11138_10_gram5_run0Rows.map Grid.ofRows
private theorem box11138_10_gram5_run0_eq : (box11138_10_gram3_right.bind (run row11138Orientation.signs 32 0xb384b49393a7a387b384b493a871b384b493814393a7a387b3848473a871437184b9b39898a793a7a964a1648164716484b998a763a7a6976194a974a6749374a17491749764a843)) = box11138_10_gram5_run0 := by decide +kernel

private def box11138_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram5_run0.bind (run row11138Orientation.signs 4 0xb384b49393a7a387))).map Grid.toRows)
private def box11138_10_gram5_run32 : Option (Grid 12) := box11138_10_gram5_run32Rows.map Grid.ofRows
private theorem box11138_10_gram5_run32_eq : (box11138_10_gram5_run0.bind (run row11138Orientation.signs 4 0xb384b49393a7a387)) = box11138_10_gram5_run32 := by decide +kernel

private theorem box11138_10_gram5_run : box11138_10_gram3_right.bind (run row11138Orientation.signs 36 0xb384b49393a7a387b384b493a871b384b493814393a7a387b3848473a871437184b9b39898a793a7a964a1648164716484b998a763a7a6976194a974a6749374a17491749764a843) = box11138_10_gram5_run32 :=
  run_from_eq row11138Orientation.signs 32 4 0xb384b49393a7a387b384b493a871b384b493814393a7a387b3848473a871437184b9b39898a793a7a964a1648164716484b998a763a7a6976194a974a6749374a17491749764a843 box11138_10_gram5_run0_eq (box11138_10_gram5_run32_eq)

private def box11138_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram5_run32 0 0 3 4 (35909260808789) false).map Grid.toRows)
private def box11138_10_gram5_left : Option (Grid 12) := box11138_10_gram5_leftRows.map Grid.ofRows
private theorem box11138_10_gram5_left_eq : splitChild? row11138Orientation.signs box11138_10_gram5_run32 0 0 3 4 (35909260808789) false = box11138_10_gram5_left := by decide +kernel

private def box11138_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram5_run32 0 0 3 4 (35909260808789) true).map Grid.toRows)
private def box11138_10_gram5_right : Option (Grid 12) := box11138_10_gram5_rightRows.map Grid.ofRows
private theorem box11138_10_gram5_right_eq : splitChild? row11138Orientation.signs box11138_10_gram5_run32 0 0 3 4 (35909260808789) true = box11138_10_gram5_right := by decide +kernel

private def box11138_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram5_left.bind (run row11138Orientation.signs 31 0x312032a621a6a2b5b2a532b4a674a174a164ba93b4937483ba43b243a243324084b998a763a7b3946394b384a674a374937497649364b493748384734031))).map Grid.toRows)
private def box11138_10_gram6_run0 : Option (Grid 12) := box11138_10_gram6_run0Rows.map Grid.ofRows
private theorem box11138_10_gram6_run0_eq : (box11138_10_gram5_left.bind (run row11138Orientation.signs 31 0x312032a621a6a2b5b2a532b4a674a174a164ba93b4937483ba43b243a243324084b998a763a7b3946394b384a674a374937497649364b493748384734031)) = box11138_10_gram6_run0 := by decide +kernel

private theorem box11138_10_gram6_run : box11138_10_gram5_left.bind (run row11138Orientation.signs 31 0x312032a621a6a2b5b2a532b4a674a174a164ba93b4937483ba43b243a243324084b998a763a7b3946394b384a674a374937497649364b493748384734031) = box11138_10_gram6_run0 :=
  box11138_10_gram6_run0_eq

def box11138_10_gram6 : Tree 12 := .close 31 0x312032a621a6a2b5b2a532b4a674a174a164ba93b4937483ba43b243a243324084b998a763a7b3946394b384a674a374937497649364b493748384734031
private theorem box11138_10_gram6_checked : box11138_10_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram6_run (by decide +kernel)

private def box11138_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram5_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_10_gram7_run0 : Option (Grid 12) := box11138_10_gram7_run0Rows.map Grid.ofRows
private theorem box11138_10_gram7_run0_eq : (box11138_10_gram5_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_10_gram7_run0 := by decide +kernel

private theorem box11138_10_gram7_run : box11138_10_gram5_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_10_gram7_run0 :=
  box11138_10_gram7_run0_eq

def box11138_10_gram7 : Tree 12 := .close 1 0x7043
private theorem box11138_10_gram7_checked : box11138_10_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram7_run (by decide +kernel)

def box11138_10_gram5 : Tree 12 := .split 36 0xb384b49393a7a387b384b493a871b384b493814393a7a387b3848473a871437184b9b39898a793a7a964a1648164716484b998a763a7a6976194a974a6749374a17491749764a843 3 4 (35909260808789) box11138_10_gram6 box11138_10_gram7
private theorem box11138_10_gram5_checked : box11138_10_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram5_run box11138_10_gram5_left_eq box11138_10_gram5_right_eq box11138_10_gram6_checked box11138_10_gram7_checked

def box11138_10_gram3 : Tree 12 := .split 13 0x84a7a8618143a671437174617164847343a76194a674a1749174 4 7 (-184933995961775) box11138_10_gram4 box11138_10_gram5
private theorem box11138_10_gram3_checked : box11138_10_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram3_run box11138_10_gram3_left_eq box11138_10_gram3_right_eq box11138_10_gram4_checked box11138_10_gram5_checked

private theorem box11138_10_gram8_run : box11138_10_gram2_right.bind (run row11138Orientation.signs 0 0x0) = box11138_10_gram2_right :=
  run_from_zero row11138Orientation.signs 0 box11138_10_gram2_right

private def box11138_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram2_right 0 0 3 4 (48307928430330) false).map Grid.toRows)
private def box11138_10_gram8_left : Option (Grid 12) := box11138_10_gram8_leftRows.map Grid.ofRows
private theorem box11138_10_gram8_left_eq : splitChild? row11138Orientation.signs box11138_10_gram2_right 0 0 3 4 (48307928430330) false = box11138_10_gram8_left := by decide +kernel

private def box11138_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram2_right 0 0 3 4 (48307928430330) true).map Grid.toRows)
private def box11138_10_gram8_right : Option (Grid 12) := box11138_10_gram8_rightRows.map Grid.ofRows
private theorem box11138_10_gram8_right_eq : splitChild? row11138Orientation.signs box11138_10_gram2_right 0 0 3 4 (48307928430330) true = box11138_10_gram8_right := by decide +kernel

private def box11138_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram8_left.bind (run row11138Orientation.signs 3 0x827332404031))).map Grid.toRows)
private def box11138_10_gram9_run0 : Option (Grid 12) := box11138_10_gram9_run0Rows.map Grid.ofRows
private theorem box11138_10_gram9_run0_eq : (box11138_10_gram8_left.bind (run row11138Orientation.signs 3 0x827332404031)) = box11138_10_gram9_run0 := by decide +kernel

private theorem box11138_10_gram9_run : box11138_10_gram8_left.bind (run row11138Orientation.signs 3 0x827332404031) = box11138_10_gram9_run0 :=
  box11138_10_gram9_run0_eq

private def box11138_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram9_run0 0 0 4 7 (-148021022873252) false).map Grid.toRows)
private def box11138_10_gram9_left : Option (Grid 12) := box11138_10_gram9_leftRows.map Grid.ofRows
private theorem box11138_10_gram9_left_eq : splitChild? row11138Orientation.signs box11138_10_gram9_run0 0 0 4 7 (-148021022873252) false = box11138_10_gram9_left := by decide +kernel

private def box11138_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram9_run0 0 0 4 7 (-148021022873252) true).map Grid.toRows)
private def box11138_10_gram9_right : Option (Grid 12) := box11138_10_gram9_rightRows.map Grid.ofRows
private theorem box11138_10_gram9_right_eq : splitChild? row11138Orientation.signs box11138_10_gram9_run0 0 0 4 7 (-148021022873252) true = box11138_10_gram9_right := by decide +kernel

private def box11138_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram9_left.bind (run row11138Orientation.signs 14 0x84b998a7a84384a7a84384a7a296a964a86363a763a4a67497648473))).map Grid.toRows)
private def box11138_10_gram10_run0 : Option (Grid 12) := box11138_10_gram10_run0Rows.map Grid.ofRows
private theorem box11138_10_gram10_run0_eq : (box11138_10_gram9_left.bind (run row11138Orientation.signs 14 0x84b998a7a84384a7a84384a7a296a964a86363a763a4a67497648473)) = box11138_10_gram10_run0 := by decide +kernel

private theorem box11138_10_gram10_run : box11138_10_gram9_left.bind (run row11138Orientation.signs 14 0x84b998a7a84384a7a84384a7a296a964a86363a763a4a67497648473) = box11138_10_gram10_run0 :=
  box11138_10_gram10_run0_eq

private def box11138_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram10_run0 0 0 3 4 (36356823647290) false).map Grid.toRows)
private def box11138_10_gram10_left : Option (Grid 12) := box11138_10_gram10_leftRows.map Grid.ofRows
private theorem box11138_10_gram10_left_eq : splitChild? row11138Orientation.signs box11138_10_gram10_run0 0 0 3 4 (36356823647290) false = box11138_10_gram10_left := by decide +kernel

private def box11138_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram10_run0 0 0 3 4 (36356823647290) true).map Grid.toRows)
private def box11138_10_gram10_right : Option (Grid 12) := box11138_10_gram10_rightRows.map Grid.ofRows
private theorem box11138_10_gram10_right_eq : splitChild? row11138Orientation.signs box11138_10_gram10_run0 0 0 3 4 (36356823647290) true = box11138_10_gram10_right := by decide +kernel

private def box11138_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram10_left.bind (run row11138Orientation.signs 7 0xa84384b998a732408473a8434031))).map Grid.toRows)
private def box11138_10_gram11_run0 : Option (Grid 12) := box11138_10_gram11_run0Rows.map Grid.ofRows
private theorem box11138_10_gram11_run0_eq : (box11138_10_gram10_left.bind (run row11138Orientation.signs 7 0xa84384b998a732408473a8434031)) = box11138_10_gram11_run0 := by decide +kernel

private theorem box11138_10_gram11_run : box11138_10_gram10_left.bind (run row11138Orientation.signs 7 0xa84384b998a732408473a8434031) = box11138_10_gram11_run0 :=
  box11138_10_gram11_run0_eq

private def box11138_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram11_run0 0 0 4 7 (-157992798746839) false).map Grid.toRows)
private def box11138_10_gram11_left : Option (Grid 12) := box11138_10_gram11_leftRows.map Grid.ofRows
private theorem box11138_10_gram11_left_eq : splitChild? row11138Orientation.signs box11138_10_gram11_run0 0 0 4 7 (-157992798746839) false = box11138_10_gram11_left := by decide +kernel

private def box11138_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram11_run0 0 0 4 7 (-157992798746839) true).map Grid.toRows)
private def box11138_10_gram11_right : Option (Grid 12) := box11138_10_gram11_rightRows.map Grid.ofRows
private theorem box11138_10_gram11_right_eq : splitChild? row11138Orientation.signs box11138_10_gram11_run0 0 0 4 7 (-157992798746839) true = box11138_10_gram11_right := by decide +kernel

private def box11138_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram11_left.bind (run row11138Orientation.signs 27 0x42b8b2a582b4b2848264ba93b493a243824384b998a793a7a38732b4b384a964a864b49384b9b39898a793a7a974a674937497648473))).map Grid.toRows)
private def box11138_10_gram12_run0 : Option (Grid 12) := box11138_10_gram12_run0Rows.map Grid.ofRows
private theorem box11138_10_gram12_run0_eq : (box11138_10_gram11_left.bind (run row11138Orientation.signs 27 0x42b8b2a582b4b2848264ba93b493a243824384b998a793a7a38732b4b384a964a864b49384b9b39898a793a7a974a674937497648473)) = box11138_10_gram12_run0 := by decide +kernel

private theorem box11138_10_gram12_run : box11138_10_gram11_left.bind (run row11138Orientation.signs 27 0x42b8b2a582b4b2848264ba93b493a243824384b998a793a7a38732b4b384a964a864b49384b9b39898a793a7a974a674937497648473) = box11138_10_gram12_run0 :=
  box11138_10_gram12_run0_eq

def box11138_10_gram12 : Tree 12 := .close 27 0x42b8b2a582b4b2848264ba93b493a243824384b998a793a7a38732b4b384a964a864b49384b9b39898a793a7a974a674937497648473
private theorem box11138_10_gram12_checked : box11138_10_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram12_run (by decide +kernel)

private def box11138_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram11_right.bind (run row11138Orientation.signs 30 0xb2a5b284ba93b493a243824384b998a7a38732b4b384a86493648264b493a84384b9b39898a76374a964a8649364a84384b998a763a4a67493749764))).map Grid.toRows)
private def box11138_10_gram13_run0 : Option (Grid 12) := box11138_10_gram13_run0Rows.map Grid.ofRows
private theorem box11138_10_gram13_run0_eq : (box11138_10_gram11_right.bind (run row11138Orientation.signs 30 0xb2a5b284ba93b493a243824384b998a7a38732b4b384a86493648264b493a84384b9b39898a76374a964a8649364a84384b998a763a4a67493749764)) = box11138_10_gram13_run0 := by decide +kernel

private theorem box11138_10_gram13_run : box11138_10_gram11_right.bind (run row11138Orientation.signs 30 0xb2a5b284ba93b493a243824384b998a7a38732b4b384a86493648264b493a84384b9b39898a76374a964a8649364a84384b998a763a4a67493749764) = box11138_10_gram13_run0 :=
  box11138_10_gram13_run0_eq

def box11138_10_gram13 : Tree 12 := .close 30 0xb2a5b284ba93b493a243824384b998a7a38732b4b384a86493648264b493a84384b9b39898a76374a964a8649364a84384b998a763a4a67493749764
private theorem box11138_10_gram13_checked : box11138_10_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram13_run (by decide +kernel)

def box11138_10_gram11 : Tree 12 := .split 7 0xa84384b998a732408473a8434031 4 7 (-157992798746839) box11138_10_gram12 box11138_10_gram13
private theorem box11138_10_gram11_checked : box11138_10_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram10_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram11_run box11138_10_gram11_left_eq box11138_10_gram11_right_eq box11138_10_gram12_checked box11138_10_gram13_checked

private def box11138_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram10_right.bind (run row11138Orientation.signs 32 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783b24354a25062b3425042b39898a7429692866084b493a843b2438243804384b9b39898a772a3b4938273a843a243324084b9b39898a7937493648473a8434031))).map Grid.toRows)
private def box11138_10_gram14_run0 : Option (Grid 12) := box11138_10_gram14_run0Rows.map Grid.ofRows
private theorem box11138_10_gram14_run0_eq : (box11138_10_gram10_right.bind (run row11138Orientation.signs 32 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783b24354a25062b3425042b39898a7429692866084b493a843b2438243804384b9b39898a772a3b4938273a843a243324084b9b39898a7937493648473a8434031)) = box11138_10_gram14_run0 := by decide +kernel

private def box11138_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram14_run0.bind (run row11138Orientation.signs 14 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783))).map Grid.toRows)
private def box11138_10_gram14_run32 : Option (Grid 12) := box11138_10_gram14_run32Rows.map Grid.ofRows
private theorem box11138_10_gram14_run32_eq : (box11138_10_gram14_run0.bind (run row11138Orientation.signs 14 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783)) = box11138_10_gram14_run32 := by decide +kernel

private theorem box11138_10_gram14_run : box11138_10_gram10_right.bind (run row11138Orientation.signs 46 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783b24354a25062b3425042b39898a7429692866084b493a843b2438243804384b9b39898a772a3b4938273a843a243324084b9b39898a7937493648473a8434031) = box11138_10_gram14_run32 :=
  run_from_eq row11138Orientation.signs 32 14 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783b24354a25062b3425042b39898a7429692866084b493a843b2438243804384b9b39898a772a3b4938273a843a243324084b9b39898a7937493648473a8434031 box11138_10_gram14_run0_eq (box11138_10_gram14_run32_eq)

def box11138_10_gram14 : Tree 12 := .close 46 0xb29892b782b5b2a5b284b493b783b483b3428540b4a993b8ba97b783b24354a25062b3425042b39898a7429692866084b493a843b2438243804384b9b39898a772a3b4938273a843a243324084b9b39898a7937493648473a8434031
private theorem box11138_10_gram14_checked : box11138_10_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram10_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram14_run (by decide +kernel)

def box11138_10_gram10 : Tree 12 := .split 14 0x84b998a7a84384a7a84384a7a296a964a86363a763a4a67497648473 3 4 (36356823647290) box11138_10_gram11 box11138_10_gram14
private theorem box11138_10_gram10_checked : box11138_10_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram10_run box11138_10_gram10_left_eq box11138_10_gram10_right_eq box11138_10_gram11_checked box11138_10_gram14_checked

private def box11138_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram9_right.bind (run row11138Orientation.signs 9 0xb4a984a7a9648273a86363a472a4a6749764))).map Grid.toRows)
private def box11138_10_gram15_run0 : Option (Grid 12) := box11138_10_gram15_run0Rows.map Grid.ofRows
private theorem box11138_10_gram15_run0_eq : (box11138_10_gram9_right.bind (run row11138Orientation.signs 9 0xb4a984a7a9648273a86363a472a4a6749764)) = box11138_10_gram15_run0 := by decide +kernel

private theorem box11138_10_gram15_run : box11138_10_gram9_right.bind (run row11138Orientation.signs 9 0xb4a984a7a9648273a86363a472a4a6749764) = box11138_10_gram15_run0 :=
  box11138_10_gram15_run0_eq

private def box11138_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram15_run0 0 0 3 4 (36356823647290) false).map Grid.toRows)
private def box11138_10_gram15_left : Option (Grid 12) := box11138_10_gram15_leftRows.map Grid.ofRows
private theorem box11138_10_gram15_left_eq : splitChild? row11138Orientation.signs box11138_10_gram15_run0 0 0 3 4 (36356823647290) false = box11138_10_gram15_left := by decide +kernel

private def box11138_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram15_run0 0 0 3 4 (36356823647290) true).map Grid.toRows)
private def box11138_10_gram15_right : Option (Grid 12) := box11138_10_gram15_rightRows.map Grid.ofRows
private theorem box11138_10_gram15_right_eq : splitChild? row11138Orientation.signs box11138_10_gram15_run0 0 0 3 4 (36356823647290) true = box11138_10_gram15_right := by decide +kernel

private def box11138_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram15_left.bind (run row11138Orientation.signs 18 0xb2a5b284ba93b493b384b493a243a3979374936463748243324063a4b384826484734031))).map Grid.toRows)
private def box11138_10_gram16_run0 : Option (Grid 12) := box11138_10_gram16_run0Rows.map Grid.ofRows
private theorem box11138_10_gram16_run0_eq : (box11138_10_gram15_left.bind (run row11138Orientation.signs 18 0xb2a5b284ba93b493b384b493a243a3979374936463748243324063a4b384826484734031)) = box11138_10_gram16_run0 := by decide +kernel

private theorem box11138_10_gram16_run : box11138_10_gram15_left.bind (run row11138Orientation.signs 18 0xb2a5b284ba93b493b384b493a243a3979374936463748243324063a4b384826484734031) = box11138_10_gram16_run0 :=
  box11138_10_gram16_run0_eq

def box11138_10_gram16 : Tree 12 := .close 18 0xb2a5b284ba93b493b384b493a243a3979374936463748243324063a4b384826484734031
private theorem box11138_10_gram16_checked : box11138_10_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram16_run (by decide +kernel)

private def box11138_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram15_right.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b4829342b39898a742868264b2438243a87293728462b39898a7a86482648473a863924382439372634284b998a784a74276936472a3a863a2436342324093744031))).map Grid.toRows)
private def box11138_10_gram17_run0 : Option (Grid 12) := box11138_10_gram17_run0Rows.map Grid.ofRows
private theorem box11138_10_gram17_run0_eq : (box11138_10_gram15_right.bind (run row11138Orientation.signs 32 0x73b8b794b394b493b4829342b39898a742868264b2438243a87293728462b39898a7a86482648473a863924382439372634284b998a784a74276936472a3a863a2436342324093744031)) = box11138_10_gram17_run0 := by decide +kernel

private def box11138_10_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram17_run0.bind (run row11138Orientation.signs 5 0x73b8b794b394b493b482))).map Grid.toRows)
private def box11138_10_gram17_run32 : Option (Grid 12) := box11138_10_gram17_run32Rows.map Grid.ofRows
private theorem box11138_10_gram17_run32_eq : (box11138_10_gram17_run0.bind (run row11138Orientation.signs 5 0x73b8b794b394b493b482)) = box11138_10_gram17_run32 := by decide +kernel

private theorem box11138_10_gram17_run : box11138_10_gram15_right.bind (run row11138Orientation.signs 37 0x73b8b794b394b493b4829342b39898a742868264b2438243a87293728462b39898a7a86482648473a863924382439372634284b998a784a74276936472a3a863a2436342324093744031) = box11138_10_gram17_run32 :=
  run_from_eq row11138Orientation.signs 32 5 0x73b8b794b394b493b4829342b39898a742868264b2438243a87293728462b39898a7a86482648473a863924382439372634284b998a784a74276936472a3a863a2436342324093744031 box11138_10_gram17_run0_eq (box11138_10_gram17_run32_eq)

def box11138_10_gram17 : Tree 12 := .close 37 0x73b8b794b394b493b4829342b39898a742868264b2438243a87293728462b39898a7a86482648473a863924382439372634284b998a784a74276936472a3a863a2436342324093744031
private theorem box11138_10_gram17_checked : box11138_10_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram17_run (by decide +kernel)

def box11138_10_gram15 : Tree 12 := .split 9 0xb4a984a7a9648273a86363a472a4a6749764 3 4 (36356823647290) box11138_10_gram16 box11138_10_gram17
private theorem box11138_10_gram15_checked : box11138_10_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram15_run box11138_10_gram15_left_eq box11138_10_gram15_right_eq box11138_10_gram16_checked box11138_10_gram17_checked

def box11138_10_gram9 : Tree 12 := .split 3 0x827332404031 4 7 (-148021022873252) box11138_10_gram10 box11138_10_gram15
private theorem box11138_10_gram9_checked : box11138_10_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram9_run box11138_10_gram9_left_eq box11138_10_gram9_right_eq box11138_10_gram10_checked box11138_10_gram15_checked

private def box11138_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram8_right.bind (run row11138Orientation.signs 1 0x4031))).map Grid.toRows)
private def box11138_10_gram18_run0 : Option (Grid 12) := box11138_10_gram18_run0Rows.map Grid.ofRows
private theorem box11138_10_gram18_run0_eq : (box11138_10_gram8_right.bind (run row11138Orientation.signs 1 0x4031)) = box11138_10_gram18_run0 := by decide +kernel

private theorem box11138_10_gram18_run : box11138_10_gram8_right.bind (run row11138Orientation.signs 1 0x4031) = box11138_10_gram18_run0 :=
  box11138_10_gram18_run0_eq

private def box11138_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram18_run0 0 0 4 7 (-148021022873252) false).map Grid.toRows)
private def box11138_10_gram18_left : Option (Grid 12) := box11138_10_gram18_leftRows.map Grid.ofRows
private theorem box11138_10_gram18_left_eq : splitChild? row11138Orientation.signs box11138_10_gram18_run0 0 0 4 7 (-148021022873252) false = box11138_10_gram18_left := by decide +kernel

private def box11138_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram18_run0 0 0 4 7 (-148021022873252) true).map Grid.toRows)
private def box11138_10_gram18_right : Option (Grid 12) := box11138_10_gram18_rightRows.map Grid.ofRows
private theorem box11138_10_gram18_right_eq : splitChild? row11138Orientation.signs box11138_10_gram18_run0 0 0 4 7 (-148021022873252) true = box11138_10_gram18_right := by decide +kernel

private def box11138_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram18_left.bind (run row11138Orientation.signs 27 0x42b8b497b2a5b7838273b342ba9772a3b493b783b243a243b342b493324084b9b39898a7a9649364a86363a76394a674937497648473))).map Grid.toRows)
private def box11138_10_gram19_run0 : Option (Grid 12) := box11138_10_gram19_run0Rows.map Grid.ofRows
private theorem box11138_10_gram19_run0_eq : (box11138_10_gram18_left.bind (run row11138Orientation.signs 27 0x42b8b497b2a5b7838273b342ba9772a3b493b783b243a243b342b493324084b9b39898a7a9649364a86363a76394a674937497648473)) = box11138_10_gram19_run0 := by decide +kernel

private theorem box11138_10_gram19_run : box11138_10_gram18_left.bind (run row11138Orientation.signs 27 0x42b8b497b2a5b7838273b342ba9772a3b493b783b243a243b342b493324084b9b39898a7a9649364a86363a76394a674937497648473) = box11138_10_gram19_run0 :=
  box11138_10_gram19_run0_eq

def box11138_10_gram19 : Tree 12 := .close 27 0x42b8b497b2a5b7838273b342ba9772a3b493b783b243a243b342b493324084b9b39898a7a9649364a86363a76394a674937497648473
private theorem box11138_10_gram19_checked : box11138_10_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram19_run (by decide +kernel)

private def box11138_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram18_right.bind (run row11138Orientation.signs 32 0xb39886a7934084b998a7a863904390626342604232409286428660848462824084b998a786a7a8638043846263424286824384b9b4a998a786a784a793a7a9648273a8636342324063a7a67493749764))).map Grid.toRows)
private def box11138_10_gram20_run0 : Option (Grid 12) := box11138_10_gram20_run0Rows.map Grid.ofRows
private theorem box11138_10_gram20_run0_eq : (box11138_10_gram18_right.bind (run row11138Orientation.signs 32 0xb39886a7934084b998a7a863904390626342604232409286428660848462824084b998a786a7a8638043846263424286824384b9b4a998a786a784a793a7a9648273a8636342324063a7a67493749764)) = box11138_10_gram20_run0 := by decide +kernel

private def box11138_10_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram20_run0.bind (run row11138Orientation.signs 8 0xb39886a7934084b998a7a86390439062))).map Grid.toRows)
private def box11138_10_gram20_run32 : Option (Grid 12) := box11138_10_gram20_run32Rows.map Grid.ofRows
private theorem box11138_10_gram20_run32_eq : (box11138_10_gram20_run0.bind (run row11138Orientation.signs 8 0xb39886a7934084b998a7a86390439062)) = box11138_10_gram20_run32 := by decide +kernel

private theorem box11138_10_gram20_run : box11138_10_gram18_right.bind (run row11138Orientation.signs 40 0xb39886a7934084b998a7a863904390626342604232409286428660848462824084b998a786a7a8638043846263424286824384b9b4a998a786a784a793a7a9648273a8636342324063a7a67493749764) = box11138_10_gram20_run32 :=
  run_from_eq row11138Orientation.signs 32 8 0xb39886a7934084b998a7a863904390626342604232409286428660848462824084b998a786a7a8638043846263424286824384b9b4a998a786a784a793a7a9648273a8636342324063a7a67493749764 box11138_10_gram20_run0_eq (box11138_10_gram20_run32_eq)

private def box11138_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram20_run32 0 0 3 4 (60259033213370) false).map Grid.toRows)
private def box11138_10_gram20_left : Option (Grid 12) := box11138_10_gram20_leftRows.map Grid.ofRows
private theorem box11138_10_gram20_left_eq : splitChild? row11138Orientation.signs box11138_10_gram20_run32 0 0 3 4 (60259033213370) false = box11138_10_gram20_left := by decide +kernel

private def box11138_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram20_run32 0 0 3 4 (60259033213370) true).map Grid.toRows)
private def box11138_10_gram20_right : Option (Grid 12) := box11138_10_gram20_rightRows.map Grid.ofRows
private theorem box11138_10_gram20_right_eq : splitChild? row11138Orientation.signs box11138_10_gram20_run32 0 0 3 4 (60259033213370) true = box11138_10_gram20_right := by decide +kernel

private def box11138_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram20_left.bind (run row11138Orientation.signs 15 0x43b993b8b398b3949364b4826342824032404286b2438243804340313240))).map Grid.toRows)
private def box11138_10_gram21_run0 : Option (Grid 12) := box11138_10_gram21_run0Rows.map Grid.ofRows
private theorem box11138_10_gram21_run0_eq : (box11138_10_gram20_left.bind (run row11138Orientation.signs 15 0x43b993b8b398b3949364b4826342824032404286b2438243804340313240)) = box11138_10_gram21_run0 := by decide +kernel

private theorem box11138_10_gram21_run : box11138_10_gram20_left.bind (run row11138Orientation.signs 15 0x43b993b8b398b3949364b4826342824032404286b2438243804340313240) = box11138_10_gram21_run0 :=
  box11138_10_gram21_run0_eq

def box11138_10_gram21 : Tree 12 := .close 15 0x43b993b8b398b3949364b4826342824032404286b2438243804340313240
private theorem box11138_10_gram21_checked : box11138_10_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram21_run (by decide +kernel)

private def box11138_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram20_right.bind (run row11138Orientation.signs 19 0x43b993b8b39898a7b3949364a863b482634282403240428684738273b2438243804340313240))).map Grid.toRows)
private def box11138_10_gram22_run0 : Option (Grid 12) := box11138_10_gram22_run0Rows.map Grid.ofRows
private theorem box11138_10_gram22_run0_eq : (box11138_10_gram20_right.bind (run row11138Orientation.signs 19 0x43b993b8b39898a7b3949364a863b482634282403240428684738273b2438243804340313240)) = box11138_10_gram22_run0 := by decide +kernel

private theorem box11138_10_gram22_run : box11138_10_gram20_right.bind (run row11138Orientation.signs 19 0x43b993b8b39898a7b3949364a863b482634282403240428684738273b2438243804340313240) = box11138_10_gram22_run0 :=
  box11138_10_gram22_run0_eq

def box11138_10_gram22 : Tree 12 := .close 19 0x43b993b8b39898a7b3949364a863b482634282403240428684738273b2438243804340313240
private theorem box11138_10_gram22_checked : box11138_10_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram22_run (by decide +kernel)

def box11138_10_gram20 : Tree 12 := .split 40 0xb39886a7934084b998a7a863904390626342604232409286428660848462824084b998a786a7a8638043846263424286824384b9b4a998a786a784a793a7a9648273a8636342324063a7a67493749764 3 4 (60259033213370) box11138_10_gram21 box11138_10_gram22
private theorem box11138_10_gram20_checked : box11138_10_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram20_run box11138_10_gram20_left_eq box11138_10_gram20_right_eq box11138_10_gram21_checked box11138_10_gram22_checked

def box11138_10_gram18 : Tree 12 := .split 1 0x4031 4 7 (-148021022873252) box11138_10_gram19 box11138_10_gram20
private theorem box11138_10_gram18_checked : box11138_10_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram18_run box11138_10_gram18_left_eq box11138_10_gram18_right_eq box11138_10_gram19_checked box11138_10_gram20_checked

def box11138_10_gram8 : Tree 12 := .split 0 0x0 3 4 (48307928430330) box11138_10_gram9 box11138_10_gram18
private theorem box11138_10_gram8_checked : box11138_10_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram8_run box11138_10_gram8_left_eq box11138_10_gram8_right_eq box11138_10_gram9_checked box11138_10_gram18_checked

def box11138_10_gram2 : Tree 12 := .split 1 0x3210 4 7 (-167964574620426) box11138_10_gram3 box11138_10_gram8
private theorem box11138_10_gram2_checked : box11138_10_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram2_run box11138_10_gram2_left_eq box11138_10_gram2_right_eq box11138_10_gram3_checked box11138_10_gram8_checked

private def box11138_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram1_right.bind (run row11138Orientation.signs 20 0x93a763a7a6749374a96497647430a674904140317430431070434031431040314310403143104031))).map Grid.toRows)
private def box11138_10_gram23_run0 : Option (Grid 12) := box11138_10_gram23_run0Rows.map Grid.ofRows
private theorem box11138_10_gram23_run0_eq : (box11138_10_gram1_right.bind (run row11138Orientation.signs 20 0x93a763a7a6749374a96497647430a674904140317430431070434031431040314310403143104031)) = box11138_10_gram23_run0 := by decide +kernel

private theorem box11138_10_gram23_run : box11138_10_gram1_right.bind (run row11138Orientation.signs 20 0x93a763a7a6749374a96497647430a674904140317430431070434031431040314310403143104031) = box11138_10_gram23_run0 :=
  box11138_10_gram23_run0_eq

private def box11138_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram23_run0 0 0 3 4 (95312858384196) false).map Grid.toRows)
private def box11138_10_gram23_left : Option (Grid 12) := box11138_10_gram23_leftRows.map Grid.ofRows
private theorem box11138_10_gram23_left_eq : splitChild? row11138Orientation.signs box11138_10_gram23_run0 0 0 3 4 (95312858384196) false = box11138_10_gram23_left := by decide +kernel

private def box11138_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_10_gram23_run0 0 0 3 4 (95312858384196) true).map Grid.toRows)
private def box11138_10_gram23_right : Option (Grid 12) := box11138_10_gram23_rightRows.map Grid.ofRows
private theorem box11138_10_gram23_right_eq : splitChild? row11138Orientation.signs box11138_10_gram23_run0 0 0 3 4 (95312858384196) true = box11138_10_gram23_right := by decide +kernel

private def box11138_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram23_left.bind (run row11138Orientation.signs 32 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b39898a786a793a763a7a097a3875476a6749374976465a34263904353626342a8403240743084b998a793a7a097a96484738073a863a04390437043634240313240))).map Grid.toRows)
private def box11138_10_gram24_run0 : Option (Grid 12) := box11138_10_gram24_run0Rows.map Grid.ofRows
private theorem box11138_10_gram24_run0_eq : (box11138_10_gram23_left.bind (run row11138Orientation.signs 32 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b39898a786a793a763a7a097a3875476a6749374976465a34263904353626342a8403240743084b998a793a7a097a96484738073a863a04390437043634240313240)) = box11138_10_gram24_run0 := by decide +kernel

private def box11138_10_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram24_run0.bind (run row11138Orientation.signs 32 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b398))).map Grid.toRows)
private def box11138_10_gram24_run32 : Option (Grid 12) := box11138_10_gram24_run32Rows.map Grid.ofRows
private theorem box11138_10_gram24_run32_eq : (box11138_10_gram24_run0.bind (run row11138Orientation.signs 32 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b398)) = box11138_10_gram24_run32 := by decide +kernel

private def box11138_10_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram24_run32.bind (run row11138Orientation.signs 32 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b493))).map Grid.toRows)
private def box11138_10_gram24_run64 : Option (Grid 12) := box11138_10_gram24_run64Rows.map Grid.ofRows
private theorem box11138_10_gram24_run64_eq : (box11138_10_gram24_run32.bind (run row11138Orientation.signs 32 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b493)) = box11138_10_gram24_run64 := by decide +kernel

private def box11138_10_gram24_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram24_run64.bind (run row11138Orientation.signs 6 0x42b8b497b49682b5b694b783))).map Grid.toRows)
private def box11138_10_gram24_run96 : Option (Grid 12) := box11138_10_gram24_run96Rows.map Grid.ofRows
private theorem box11138_10_gram24_run96_eq : (box11138_10_gram24_run64.bind (run row11138Orientation.signs 6 0x42b8b497b49682b5b694b783)) = box11138_10_gram24_run96 := by decide +kernel

private theorem box11138_10_gram24_run : box11138_10_gram23_left.bind (run row11138Orientation.signs 102 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b39898a786a793a763a7a097a3875476a6749374976465a34263904353626342a8403240743084b998a793a7a097a96484738073a863a04390437043634240313240) = box11138_10_gram24_run96 :=
  run_from_eq row11138Orientation.signs 32 70 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b39898a786a793a763a7a097a3875476a6749374976465a34263904353626342a8403240743084b998a793a7a097a96484738073a863a04390437043634240313240 box11138_10_gram24_run0_eq (run_from_eq row11138Orientation.signs 32 38 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b398 box11138_10_gram24_run32_eq (run_from_eq row11138Orientation.signs 32 6 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b493 box11138_10_gram24_run64_eq (box11138_10_gram24_run96_eq)))

def box11138_10_gram24 : Tree 12 := .close 102 0x42b8b497b49682b5b694b783b68385634263b4825362b34263426532324053b8b39886a793a763a7a38782b5b4934263b2435362b3426342a84085403240b39893a763a7a097a38765a3b4934263b24390435362506263425042a8408240324084b953b8b39898a793a763a7a097a3876084a96465a3b493827342639043536263425342a840324084b9b39898a786a793a763a7a097a3875476a6749374976465a34263904353626342a8403240743084b998a793a7a097a96484738073a863a04390437043634240313240
private theorem box11138_10_gram24_checked : box11138_10_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box11138_10_gram24_run (by decide +kernel)

private def box11138_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_10_gram23_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_10_gram25_run0 : Option (Grid 12) := box11138_10_gram25_run0Rows.map Grid.ofRows
private theorem box11138_10_gram25_run0_eq : (box11138_10_gram23_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_10_gram25_run0 := by decide +kernel

private theorem box11138_10_gram25_run : box11138_10_gram23_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_10_gram25_run0 :=
  box11138_10_gram25_run0_eq

def box11138_10_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_10_gram25_checked : box11138_10_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box11138_10_gram25_run (by decide +kernel)

def box11138_10_gram23 : Tree 12 := .split 20 0x93a763a7a6749374a96497647430a674904140317430431070434031431040314310403143104031 3 4 (95312858384196) box11138_10_gram24 box11138_10_gram25
private theorem box11138_10_gram23_checked : box11138_10_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_10_gram23_run box11138_10_gram23_left_eq box11138_10_gram23_right_eq box11138_10_gram24_checked box11138_10_gram25_checked

def box11138_10_gram1 : Tree 12 := .split 0 0x0 3 4 (72210137996410) box11138_10_gram2 box11138_10_gram23
theorem box11138_10_gram1_checked : box11138_10_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_10_gram1_run box11138_10_gram1_left_eq box11138_10_gram1_right_eq box11138_10_gram2_checked box11138_10_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
