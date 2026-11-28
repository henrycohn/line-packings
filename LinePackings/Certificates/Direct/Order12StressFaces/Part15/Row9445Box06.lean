module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part15.Row9445Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 9445 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box9445_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row9445Pattern row9445Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box9445_6_start : Option (Grid 12) := box9445_6_startRows.map Grid.ofRows
private theorem box9445_6_start_eq : (some (angleStart row9445Pattern row9445Cuts (208959985835573, 209329421742506))) = box9445_6_start := by decide +kernel

private def box9445_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_start.bind (run row9445Orientation.signs 11 0x40314310403132604310403185ba85b9729472634361))).map Grid.toRows)
private def box9445_6_gram0_run0 : Option (Grid 12) := box9445_6_gram0_run0Rows.map Grid.ofRows
private theorem box9445_6_gram0_run0_eq : (box9445_6_start.bind (run row9445Orientation.signs 11 0x40314310403132604310403185ba85b9729472634361)) = box9445_6_gram0_run0 := by decide +kernel

private theorem box9445_6_gram0_run : box9445_6_start.bind (run row9445Orientation.signs 11 0x40314310403132604310403185ba85b9729472634361) = box9445_6_gram0_run0 :=
  box9445_6_gram0_run0_eq

private def box9445_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_6_gram0_run0 0 0 6 9 (-115585685417686) false).map Grid.toRows)
private def box9445_6_gram0_left : Option (Grid 12) := box9445_6_gram0_leftRows.map Grid.ofRows
private theorem box9445_6_gram0_left_eq : splitChild? row9445Orientation.signs box9445_6_gram0_run0 0 0 6 9 (-115585685417686) false = box9445_6_gram0_left := by decide +kernel

private def box9445_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_6_gram0_run0 0 0 6 9 (-115585685417686) true).map Grid.toRows)
private def box9445_6_gram0_right : Option (Grid 12) := box9445_6_gram0_rightRows.map Grid.ofRows
private theorem box9445_6_gram0_right_eq : splitChild? row9445Orientation.signs box9445_6_gram0_run0 0 0 6 9 (-115585685417686) true = box9445_6_gram0_right := by decide +kernel

private def box9445_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram0_left.bind (run row9445Orientation.signs 6 0x97b676b996b776b996323240))).map Grid.toRows)
private def box9445_6_gram1_run0 : Option (Grid 12) := box9445_6_gram1_run0Rows.map Grid.ofRows
private theorem box9445_6_gram1_run0_eq : (box9445_6_gram0_left.bind (run row9445Orientation.signs 6 0x97b676b996b776b996323240)) = box9445_6_gram1_run0 := by decide +kernel

private theorem box9445_6_gram1_run : box9445_6_gram0_left.bind (run row9445Orientation.signs 6 0x97b676b996b776b996323240) = box9445_6_gram1_run0 :=
  box9445_6_gram1_run0_eq

def box9445_6_gram1 : Tree 12 := .close 6 0x97b676b996b776b996323240
private theorem box9445_6_gram1_checked : box9445_6_gram1.checkToFrom row9445Orientation.signs (fun _ => false) box9445_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box9445_6_gram1_run (by decide +kernel)

private def box9445_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram0_right.bind (run row9445Orientation.signs 10 0x2140759896744031431087b974b9b49651949164))).map Grid.toRows)
private def box9445_6_gram2_run0 : Option (Grid 12) := box9445_6_gram2_run0Rows.map Grid.ofRows
private theorem box9445_6_gram2_run0_eq : (box9445_6_gram0_right.bind (run row9445Orientation.signs 10 0x2140759896744031431087b974b9b49651949164)) = box9445_6_gram2_run0 := by decide +kernel

private theorem box9445_6_gram2_run : box9445_6_gram0_right.bind (run row9445Orientation.signs 10 0x2140759896744031431087b974b9b49651949164) = box9445_6_gram2_run0 :=
  box9445_6_gram2_run0_eq

private def box9445_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_6_gram2_run0 0 0 6 9 (-86735308904039) false).map Grid.toRows)
private def box9445_6_gram2_left : Option (Grid 12) := box9445_6_gram2_leftRows.map Grid.ofRows
private theorem box9445_6_gram2_left_eq : splitChild? row9445Orientation.signs box9445_6_gram2_run0 0 0 6 9 (-86735308904039) false = box9445_6_gram2_left := by decide +kernel

private def box9445_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row9445Orientation.signs box9445_6_gram2_run0 0 0 6 9 (-86735308904039) true).map Grid.toRows)
private def box9445_6_gram2_right : Option (Grid 12) := box9445_6_gram2_rightRows.map Grid.ofRows
private theorem box9445_6_gram2_right_eq : splitChild? row9445Orientation.signs box9445_6_gram2_run0 0 0 6 9 (-86735308904039) true = box9445_6_gram2_right := by decide +kernel

private def box9445_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram2_left.bind (run row9445Orientation.signs 32 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398639893b7617471632163613221303210b398639893b7b376216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864))).map Grid.toRows)
private def box9445_6_gram3_run0 : Option (Grid 12) := box9445_6_gram3_run0Rows.map Grid.ofRows
private theorem box9445_6_gram3_run0_eq : (box9445_6_gram2_left.bind (run row9445Orientation.signs 32 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398639893b7617471632163613221303210b398639893b7b376216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864)) = box9445_6_gram3_run0 := by decide +kernel

private def box9445_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram3_run0.bind (run row9445Orientation.signs 32 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398))).map Grid.toRows)
private def box9445_6_gram3_run32 : Option (Grid 12) := box9445_6_gram3_run32Rows.map Grid.ofRows
private theorem box9445_6_gram3_run32_eq : (box9445_6_gram3_run0.bind (run row9445Orientation.signs 32 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398)) = box9445_6_gram3_run32 := by decide +kernel

private def box9445_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram3_run32.bind (run row9445Orientation.signs 21 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a295))).map Grid.toRows)
private def box9445_6_gram3_run64 : Option (Grid 12) := box9445_6_gram3_run64Rows.map Grid.ofRows
private theorem box9445_6_gram3_run64_eq : (box9445_6_gram3_run32.bind (run row9445Orientation.signs 21 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a295)) = box9445_6_gram3_run64 := by decide +kernel

private theorem box9445_6_gram3_run : box9445_6_gram2_left.bind (run row9445Orientation.signs 85 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398639893b7617471632163613221303210b398639893b7b376216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864) = box9445_6_gram3_run64 :=
  run_from_eq row9445Orientation.signs 32 53 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398639893b7617471632163613221303210b398639893b7b376216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864 box9445_6_gram3_run0_eq (run_from_eq row9445Orientation.signs 32 21 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398 box9445_6_gram3_run32_eq (box9445_6_gram3_run64_eq))

def box9445_6_gram3 : Tree 12 := .close 85 0x2195519491649263916351639643549243929632653261326321432121303210539893b7b37692a5a2956174a983a273746392637263426371632163a342613272616321432121303210b39893b7b37643764276a2956174a2739263726371632163613221303210b398639893b7617471632163613221303210b398639893b7b376216321303210b398639893b753a7a387b37621767263716387b976b974b9a9b8b3986398b4969864
private theorem box9445_6_gram3_checked : box9445_6_gram3.checkToFrom row9445Orientation.signs (fun _ => false) box9445_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box9445_6_gram3_run (by decide +kernel)

private def box9445_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram2_right.bind (run row9445Orientation.signs 32 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7b3769674986421632130321074b9b398639893b7b496b3769674986421632130321053ba74b996b8b398639853a7a387b8968796b496b3769376217676949864))).map Grid.toRows)
private def box9445_6_gram4_run0 : Option (Grid 12) := box9445_6_gram4_run0Rows.map Grid.ofRows
private theorem box9445_6_gram4_run0_eq : (box9445_6_gram2_right.bind (run row9445Orientation.signs 32 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7b3769674986421632130321074b9b398639893b7b496b3769674986421632130321053ba74b996b8b398639853a7a387b8968796b496b3769376217676949864)) = box9445_6_gram4_run0 := by decide +kernel

private def box9445_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box9445_6_gram4_run0.bind (run row9445Orientation.signs 22 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7))).map Grid.toRows)
private def box9445_6_gram4_run32 : Option (Grid 12) := box9445_6_gram4_run32Rows.map Grid.ofRows
private theorem box9445_6_gram4_run32_eq : (box9445_6_gram4_run0.bind (run row9445Orientation.signs 22 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7)) = box9445_6_gram4_run32 := by decide +kernel

private theorem box9445_6_gram4_run : box9445_6_gram2_right.bind (run row9445Orientation.signs 54 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7b3769674986421632130321074b9b398639893b7b496b3769674986421632130321053ba74b996b8b398639853a7a387b8968796b496b3769376217676949864) = box9445_6_gram4_run32 :=
  run_from_eq row9445Orientation.signs 32 22 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7b3769674986421632130321074b9b398639893b7b496b3769674986421632130321053ba74b996b8b398639853a7a387b8968796b496b3769376217676949864 box9445_6_gram4_run0_eq (box9445_6_gram4_run32_eq)

def box9445_6_gram4 : Tree 12 := .close 54 0x926565939263965392535362653232106398539893b7b3769864659321635362213032106598b398639893b7b3769674986421632130321074b9b398639893b7b496b3769674986421632130321053ba74b996b8b398639853a7a387b8968796b496b3769376217676949864
private theorem box9445_6_gram4_checked : box9445_6_gram4.checkToFrom row9445Orientation.signs (fun _ => false) box9445_6_gram2_right = true :=
  Tree.checkToFrom_close_eq box9445_6_gram4_run (by decide +kernel)

def box9445_6_gram2 : Tree 12 := .split 10 0x2140759896744031431087b974b9b49651949164 6 9 (-86735308904039) box9445_6_gram3 box9445_6_gram4
private theorem box9445_6_gram2_checked : box9445_6_gram2.checkToFrom row9445Orientation.signs (fun _ => false) box9445_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box9445_6_gram2_run box9445_6_gram2_left_eq box9445_6_gram2_right_eq box9445_6_gram3_checked box9445_6_gram4_checked

def box9445_6_gram0 : Tree 12 := .split 11 0x40314310403132604310403185ba85b9729472634361 6 9 (-115585685417686) box9445_6_gram1 box9445_6_gram2
private theorem box9445_6_gram0_checked : box9445_6_gram0.checkToFrom row9445Orientation.signs (fun _ => false) box9445_6_start = true :=
  Tree.checkToFrom_split_eq box9445_6_gram0_run box9445_6_gram0_left_eq box9445_6_gram0_right_eq box9445_6_gram1_checked box9445_6_gram2_checked

def box9445_6 : CoherenceTree 12 := .box box9445_6_gram0

theorem box9445_6_checked : box9445_6.withAngles row9445Pattern row9445Orientation.signs row9445Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row9445Pattern) (s := row9445Orientation.signs) (cuts := row9445Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box9445_6_gram0)
    box9445_6_start_eq box9445_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
