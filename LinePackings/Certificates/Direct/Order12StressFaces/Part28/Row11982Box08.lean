module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11982Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11982 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11982_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11982Pattern row11982Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box11982_8_start : Option (Grid 12) := box11982_8_startRows.map Grid.ofRows
private theorem box11982_8_start_eq : (some (angleStart row11982Pattern row11982Cuts (206743370393976, 207112806300908))) = box11982_8_start := by decide +kernel

private def box11982_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_start.bind (run row11982Orientation.signs 19 0x60322130b276327692b5b2637063b372607250727632327676327032613053a8327676323270))).map Grid.toRows)
private def box11982_8_gram0_run0 : Option (Grid 12) := box11982_8_gram0_run0Rows.map Grid.ofRows
private theorem box11982_8_gram0_run0_eq : (box11982_8_start.bind (run row11982Orientation.signs 19 0x60322130b276327692b5b2637063b372607250727632327676327032613053a8327676323270)) = box11982_8_gram0_run0 := by decide +kernel

private theorem box11982_8_gram0_run : box11982_8_start.bind (run row11982Orientation.signs 19 0x60322130b276327692b5b2637063b372607250727632327676327032613053a8327676323270) = box11982_8_gram0_run0 :=
  box11982_8_gram0_run0_eq

private def box11982_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram0_run0 0 0 0 5 (112995394090635) false).map Grid.toRows)
private def box11982_8_gram0_left : Option (Grid 12) := box11982_8_gram0_leftRows.map Grid.ofRows
private theorem box11982_8_gram0_left_eq : splitChild? row11982Orientation.signs box11982_8_gram0_run0 0 0 0 5 (112995394090635) false = box11982_8_gram0_left := by decide +kernel

private def box11982_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram0_run0 0 0 0 5 (112995394090635) true).map Grid.toRows)
private def box11982_8_gram0_right : Option (Grid 12) := box11982_8_gram0_rightRows.map Grid.ofRows
private theorem box11982_8_gram0_right_eq : splitChild? row11982Orientation.signs box11982_8_gram0_run0 0 0 0 5 (112995394090635) true = box11982_8_gram0_right := by decide +kernel

private theorem box11982_8_gram1_run : box11982_8_gram0_left.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram0_left :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram0_left

private def box11982_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram0_left 0 0 3 5 (-129366020148848) false).map Grid.toRows)
private def box11982_8_gram1_left : Option (Grid 12) := box11982_8_gram1_leftRows.map Grid.ofRows
private theorem box11982_8_gram1_left_eq : splitChild? row11982Orientation.signs box11982_8_gram0_left 0 0 3 5 (-129366020148848) false = box11982_8_gram1_left := by decide +kernel

private def box11982_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram0_left 0 0 3 5 (-129366020148848) true).map Grid.toRows)
private def box11982_8_gram1_right : Option (Grid 12) := box11982_8_gram1_rightRows.map Grid.ofRows
private theorem box11982_8_gram1_right_eq : splitChild? row11982Orientation.signs box11982_8_gram0_left 0 0 3 5 (-129366020148848) true = box11982_8_gram1_right := by decide +kernel

private theorem box11982_8_gram2_run : box11982_8_gram1_left.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram1_left :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram1_left

private def box11982_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram1_left 0 0 0 5 (67613214244363) false).map Grid.toRows)
private def box11982_8_gram2_left : Option (Grid 12) := box11982_8_gram2_leftRows.map Grid.ofRows
private theorem box11982_8_gram2_left_eq : splitChild? row11982Orientation.signs box11982_8_gram1_left 0 0 0 5 (67613214244363) false = box11982_8_gram2_left := by decide +kernel

private def box11982_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram1_left 0 0 0 5 (67613214244363) true).map Grid.toRows)
private def box11982_8_gram2_right : Option (Grid 12) := box11982_8_gram2_rightRows.map Grid.ofRows
private theorem box11982_8_gram2_right_eq : splitChild? row11982Orientation.signs box11982_8_gram1_left 0 0 0 5 (67613214244363) true = box11982_8_gram2_right := by decide +kernel

private theorem box11982_8_gram3_run : box11982_8_gram2_left.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram2_left :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram2_left

private def box11982_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram2_left 0 0 3 5 (-168239413224878) false).map Grid.toRows)
private def box11982_8_gram3_left : Option (Grid 12) := box11982_8_gram3_leftRows.map Grid.ofRows
private theorem box11982_8_gram3_left_eq : splitChild? row11982Orientation.signs box11982_8_gram2_left 0 0 3 5 (-168239413224878) false = box11982_8_gram3_left := by decide +kernel

private def box11982_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram2_left 0 0 3 5 (-168239413224878) true).map Grid.toRows)
private def box11982_8_gram3_right : Option (Grid 12) := box11982_8_gram3_rightRows.map Grid.ofRows
private theorem box11982_8_gram3_right_eq : splitChild? row11982Orientation.signs box11982_8_gram2_left 0 0 3 5 (-168239413224878) true = box11982_8_gram3_right := by decide +kernel

private def box11982_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram3_left.bind (run row11982Orientation.signs 13 0xa154a183513281702130703272a5a375327570838753a2533250))).map Grid.toRows)
private def box11982_8_gram4_run0 : Option (Grid 12) := box11982_8_gram4_run0Rows.map Grid.ofRows
private theorem box11982_8_gram4_run0_eq : (box11982_8_gram3_left.bind (run row11982Orientation.signs 13 0xa154a183513281702130703272a5a375327570838753a2533250)) = box11982_8_gram4_run0 := by decide +kernel

private theorem box11982_8_gram4_run : box11982_8_gram3_left.bind (run row11982Orientation.signs 13 0xa154a183513281702130703272a5a375327570838753a2533250) = box11982_8_gram4_run0 :=
  box11982_8_gram4_run0_eq

private def box11982_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram4_run0 0 0 3 5 (-187676109762893) false).map Grid.toRows)
private def box11982_8_gram4_left : Option (Grid 12) := box11982_8_gram4_leftRows.map Grid.ofRows
private theorem box11982_8_gram4_left_eq : splitChild? row11982Orientation.signs box11982_8_gram4_run0 0 0 3 5 (-187676109762893) false = box11982_8_gram4_left := by decide +kernel

private def box11982_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram4_run0 0 0 3 5 (-187676109762893) true).map Grid.toRows)
private def box11982_8_gram4_right : Option (Grid 12) := box11982_8_gram4_rightRows.map Grid.ofRows
private theorem box11982_8_gram4_right_eq : splitChild? row11982Orientation.signs box11982_8_gram4_run0 0 0 3 5 (-187676109762893) true = box11982_8_gram4_right := by decide +kernel

private def box11982_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram4_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_8_gram5_run0 : Option (Grid 12) := box11982_8_gram5_run0Rows.map Grid.ofRows
private theorem box11982_8_gram5_run0_eq : (box11982_8_gram4_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_8_gram5_run0 := by decide +kernel

private theorem box11982_8_gram5_run : box11982_8_gram4_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_8_gram5_run0 :=
  box11982_8_gram5_run0_eq

def box11982_8_gram5 : Tree 12 := .close 1 0x5130
private theorem box11982_8_gram5_checked : box11982_8_gram5.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram4_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram5_run (by decide +kernel)

private def box11982_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram4_right.bind (run row11982Orientation.signs 32 0xa194a9839183934242a142514321435021303210928696b542a551a4a154a183a253215354a140a1a87551a4a15487a3a183a0836532513254a1813021303285a875a37582755183827380738753a0537053))).map Grid.toRows)
private def box11982_8_gram6_run0 : Option (Grid 12) := box11982_8_gram6_run0Rows.map Grid.ofRows
private theorem box11982_8_gram6_run0_eq : (box11982_8_gram4_right.bind (run row11982Orientation.signs 32 0xa194a9839183934242a142514321435021303210928696b542a551a4a154a183a253215354a140a1a87551a4a15487a3a183a0836532513254a1813021303285a875a37582755183827380738753a0537053)) = box11982_8_gram6_run0 := by decide +kernel

private def box11982_8_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram6_run0.bind (run row11982Orientation.signs 9 0xa194a9839183934242a14251432143502130))).map Grid.toRows)
private def box11982_8_gram6_run32 : Option (Grid 12) := box11982_8_gram6_run32Rows.map Grid.ofRows
private theorem box11982_8_gram6_run32_eq : (box11982_8_gram6_run0.bind (run row11982Orientation.signs 9 0xa194a9839183934242a14251432143502130)) = box11982_8_gram6_run32 := by decide +kernel

private theorem box11982_8_gram6_run : box11982_8_gram4_right.bind (run row11982Orientation.signs 41 0xa194a9839183934242a142514321435021303210928696b542a551a4a154a183a253215354a140a1a87551a4a15487a3a183a0836532513254a1813021303285a875a37582755183827380738753a0537053) = box11982_8_gram6_run32 :=
  run_from_eq row11982Orientation.signs 32 9 0xa194a9839183934242a142514321435021303210928696b542a551a4a154a183a253215354a140a1a87551a4a15487a3a183a0836532513254a1813021303285a875a37582755183827380738753a0537053 box11982_8_gram6_run0_eq (box11982_8_gram6_run32_eq)

def box11982_8_gram6 : Tree 12 := .close 41 0xa194a9839183934242a142514321435021303210928696b542a551a4a154a183a253215354a140a1a87551a4a15487a3a183a0836532513254a1813021303285a875a37582755183827380738753a0537053
private theorem box11982_8_gram6_checked : box11982_8_gram6.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram6_run (by decide +kernel)

def box11982_8_gram4 : Tree 12 := .split 13 0xa154a183513281702130703272a5a375327570838753a2533250 3 5 (-187676109762893) box11982_8_gram5 box11982_8_gram6
private theorem box11982_8_gram4_checked : box11982_8_gram4.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram4_run box11982_8_gram4_left_eq box11982_8_gram4_right_eq box11982_8_gram5_checked box11982_8_gram6_checked

private theorem box11982_8_gram7_run : box11982_8_gram3_right.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram3_right :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram3_right

private def box11982_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram3_right 0 0 0 5 (44922124321227) false).map Grid.toRows)
private def box11982_8_gram7_left : Option (Grid 12) := box11982_8_gram7_leftRows.map Grid.ofRows
private theorem box11982_8_gram7_left_eq : splitChild? row11982Orientation.signs box11982_8_gram3_right 0 0 0 5 (44922124321227) false = box11982_8_gram7_left := by decide +kernel

private def box11982_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram3_right 0 0 0 5 (44922124321227) true).map Grid.toRows)
private def box11982_8_gram7_right : Option (Grid 12) := box11982_8_gram7_rightRows.map Grid.ofRows
private theorem box11982_8_gram7_right_eq : splitChild? row11982Orientation.signs box11982_8_gram3_right 0 0 0 5 (44922124321227) true = box11982_8_gram7_right := by decide +kernel

private def box11982_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram7_left.bind (run row11982Orientation.signs 1 0x5120))).map Grid.toRows)
private def box11982_8_gram8_run0 : Option (Grid 12) := box11982_8_gram8_run0Rows.map Grid.ofRows
private theorem box11982_8_gram8_run0_eq : (box11982_8_gram7_left.bind (run row11982Orientation.signs 1 0x5120)) = box11982_8_gram8_run0 := by decide +kernel

private theorem box11982_8_gram8_run : box11982_8_gram7_left.bind (run row11982Orientation.signs 1 0x5120) = box11982_8_gram8_run0 :=
  box11982_8_gram8_run0_eq

private def box11982_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram8_run0 0 0 3 5 (-148802716686863) false).map Grid.toRows)
private def box11982_8_gram8_left : Option (Grid 12) := box11982_8_gram8_leftRows.map Grid.ofRows
private theorem box11982_8_gram8_left_eq : splitChild? row11982Orientation.signs box11982_8_gram8_run0 0 0 3 5 (-148802716686863) false = box11982_8_gram8_left := by decide +kernel

private def box11982_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram8_run0 0 0 3 5 (-148802716686863) true).map Grid.toRows)
private def box11982_8_gram8_right : Option (Grid 12) := box11982_8_gram8_rightRows.map Grid.ofRows
private theorem box11982_8_gram8_right_eq : splitChild? row11982Orientation.signs box11982_8_gram8_run0 0 0 3 5 (-148802716686863) true = box11982_8_gram8_right := by decide +kernel

private def box11982_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram8_left.bind (run row11982Orientation.signs 19 0x51a4a183815051a4a183928681709687a875a37582757083827380738753a053703232505130))).map Grid.toRows)
private def box11982_8_gram9_run0 : Option (Grid 12) := box11982_8_gram9_run0Rows.map Grid.ofRows
private theorem box11982_8_gram9_run0_eq : (box11982_8_gram8_left.bind (run row11982Orientation.signs 19 0x51a4a183815051a4a183928681709687a875a37582757083827380738753a053703232505130)) = box11982_8_gram9_run0 := by decide +kernel

private theorem box11982_8_gram9_run : box11982_8_gram8_left.bind (run row11982Orientation.signs 19 0x51a4a183815051a4a183928681709687a875a37582757083827380738753a053703232505130) = box11982_8_gram9_run0 :=
  box11982_8_gram9_run0_eq

private def box11982_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram9_run0 0 0 0 5 (33576579359659) false).map Grid.toRows)
private def box11982_8_gram9_left : Option (Grid 12) := box11982_8_gram9_leftRows.map Grid.ofRows
private theorem box11982_8_gram9_left_eq : splitChild? row11982Orientation.signs box11982_8_gram9_run0 0 0 0 5 (33576579359659) false = box11982_8_gram9_left := by decide +kernel

private def box11982_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram9_run0 0 0 0 5 (33576579359659) true).map Grid.toRows)
private def box11982_8_gram9_right : Option (Grid 12) := box11982_8_gram9_rightRows.map Grid.ofRows
private theorem box11982_8_gram9_right_eq : splitChild? row11982Orientation.signs box11982_8_gram9_run0 0 0 0 5 (33576579359659) true = box11982_8_gram9_right := by decide +kernel

private def box11982_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram9_left.bind (run row11982Orientation.signs 32 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a15470326032657196514251905140519041823154a02130512043103210a07561729152763265326132703240a170512150213051203210a07591a451a4a18361728150215021305120))).map Grid.toRows)
private def box11982_8_gram10_run0 : Option (Grid 12) := box11982_8_gram10_run0Rows.map Grid.ofRows
private theorem box11982_8_gram10_run0_eq : (box11982_8_gram9_left.bind (run row11982Orientation.signs 32 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a15470326032657196514251905140519041823154a02130512043103210a07561729152763265326132703240a170512150213051203210a07591a451a4a18361728150215021305120)) = box11982_8_gram10_run0 := by decide +kernel

private def box11982_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram10_run0.bind (run row11982Orientation.signs 27 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a1547032603265719651))).map Grid.toRows)
private def box11982_8_gram10_run32 : Option (Grid 12) := box11982_8_gram10_run32Rows.map Grid.ofRows
private theorem box11982_8_gram10_run32_eq : (box11982_8_gram10_run0.bind (run row11982Orientation.signs 27 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a1547032603265719651)) = box11982_8_gram10_run32 := by decide +kernel

private theorem box11982_8_gram10_run : box11982_8_gram9_left.bind (run row11982Orientation.signs 59 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a15470326032657196514251905140519041823154a02130512043103210a07561729152763265326132703240a170512150213051203210a07591a451a4a18361728150215021305120) = box11982_8_gram10_run32 :=
  run_from_eq row11982Orientation.signs 32 27 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a15470326032657196514251905140519041823154a02130512043103210a07561729152763265326132703240a170512150213051203210a07591a451a4a18361728150215021305120 box11982_8_gram10_run0_eq (box11982_8_gram10_run32_eq)

def box11982_8_gram10 : Tree 12 := .close 59 0xa983a94343929372934242a192514251a9419231432154a097609350a250425021303210928690856085a075a15470326032657196514251905140519041823154a02130512043103210a07561729152763265326132703240a170512150213051203210a07591a451a4a18361728150215021305120
private theorem box11982_8_gram10_checked : box11982_8_gram10.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram10_run (by decide +kernel)

private def box11982_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram9_right.bind (run row11982Orientation.signs 32 0x9321213032109286219591a4a963a6529652653292519231935091502130908590519041a673915240a191a451a4a154a183a083a253a0533250815051302130))).map Grid.toRows)
private def box11982_8_gram11_run0 : Option (Grid 12) := box11982_8_gram11_run0Rows.map Grid.ofRows
private theorem box11982_8_gram11_run0_eq : (box11982_8_gram9_right.bind (run row11982Orientation.signs 32 0x9321213032109286219591a4a963a6529652653292519231935091502130908590519041a673915240a191a451a4a154a183a083a253a0533250815051302130)) = box11982_8_gram11_run0 := by decide +kernel

private theorem box11982_8_gram11_run : box11982_8_gram9_right.bind (run row11982Orientation.signs 32 0x9321213032109286219591a4a963a6529652653292519231935091502130908590519041a673915240a191a451a4a154a183a083a253a0533250815051302130) = box11982_8_gram11_run0 :=
  box11982_8_gram11_run0_eq

def box11982_8_gram11 : Tree 12 := .close 32 0x9321213032109286219591a4a963a6529652653292519231935091502130908590519041a673915240a191a451a4a154a183a083a253a0533250815051302130
private theorem box11982_8_gram11_checked : box11982_8_gram11.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram11_run (by decide +kernel)

def box11982_8_gram9 : Tree 12 := .split 19 0x51a4a183815051a4a183928681709687a875a37582757083827380738753a053703232505130 0 5 (33576579359659) box11982_8_gram10 box11982_8_gram11
private theorem box11982_8_gram9_checked : box11982_8_gram9.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram9_run box11982_8_gram9_left_eq box11982_8_gram9_right_eq box11982_8_gram10_checked box11982_8_gram11_checked

private def box11982_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram8_right.bind (run row11982Orientation.signs 32 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a183603290519031815021305120321091a4a1838073915276326532703221303210817581502150513092865183a6738172607296878276a985978593857085a875a3759375657382738753))).map Grid.toRows)
private def box11982_8_gram12_run0 : Option (Grid 12) := box11982_8_gram12_run0Rows.map Grid.ofRows
private theorem box11982_8_gram12_run0_eq : (box11982_8_gram8_right.bind (run row11982Orientation.signs 32 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a183603290519031815021305120321091a4a1838073915276326532703221303210817581502150513092865183a6738172607296878276a985978593857085a875a3759375657382738753)) = box11982_8_gram12_run0 := by decide +kernel

private def box11982_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram12_run0.bind (run row11982Orientation.signs 32 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a18360329051903181502130))).map Grid.toRows)
private def box11982_8_gram12_run32 : Option (Grid 12) := box11982_8_gram12_run32Rows.map Grid.ofRows
private theorem box11982_8_gram12_run32_eq : (box11982_8_gram12_run0.bind (run row11982Orientation.signs 32 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a18360329051903181502130)) = box11982_8_gram12_run32 := by decide +kernel

private def box11982_8_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram12_run32.bind (run row11982Orientation.signs 9 0xa963a653a943639293629652439192519231))).map Grid.toRows)
private def box11982_8_gram12_run64 : Option (Grid 12) := box11982_8_gram12_run64Rows.map Grid.ofRows
private theorem box11982_8_gram12_run64_eq : (box11982_8_gram12_run32.bind (run row11982Orientation.signs 9 0xa963a653a943639293629652439192519231)) = box11982_8_gram12_run64 := by decide +kernel

private theorem box11982_8_gram12_run : box11982_8_gram8_right.bind (run row11982Orientation.signs 73 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a183603290519031815021305120321091a4a1838073915276326532703221303210817581502150513092865183a6738172607296878276a985978593857085a875a3759375657382738753) = box11982_8_gram12_run64 :=
  run_from_eq row11982Orientation.signs 32 41 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a183603290519031815021305120321091a4a1838073915276326532703221303210817581502150513092865183a6738172607296878276a985978593857085a875a3759375657382738753 box11982_8_gram12_run0_eq (run_from_eq row11982Orientation.signs 32 9 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a18360329051903181502130 box11982_8_gram12_run32_eq (box11982_8_gram12_run64_eq))

def box11982_8_gram12 : Tree 12 := .close 73 0xa963a653a94363929362965243919251923193216590958096502130321093a89286937591a482a3a183915292719051a9419760965081502130512032109286908591a482a3a183603290519031815021305120321091a4a1838073915276326532703221303210817581502150513092865183a6738172607296878276a985978593857085a875a3759375657382738753
private theorem box11982_8_gram12_checked : box11982_8_gram12.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram8_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram12_run (by decide +kernel)

def box11982_8_gram8 : Tree 12 := .split 1 0x5120 3 5 (-148802716686863) box11982_8_gram9 box11982_8_gram12
private theorem box11982_8_gram8_checked : box11982_8_gram8.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram8_run box11982_8_gram8_left_eq box11982_8_gram8_right_eq box11982_8_gram9_checked box11982_8_gram12_checked

private theorem box11982_8_gram13_run : box11982_8_gram7_right.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram7_right :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram7_right

private def box11982_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram7_right 0 0 3 5 (-148802716686863) false).map Grid.toRows)
private def box11982_8_gram13_left : Option (Grid 12) := box11982_8_gram13_leftRows.map Grid.ofRows
private theorem box11982_8_gram13_left_eq : splitChild? row11982Orientation.signs box11982_8_gram7_right 0 0 3 5 (-148802716686863) false = box11982_8_gram13_left := by decide +kernel

private def box11982_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram7_right 0 0 3 5 (-148802716686863) true).map Grid.toRows)
private def box11982_8_gram13_right : Option (Grid 12) := box11982_8_gram13_rightRows.map Grid.ofRows
private theorem box11982_8_gram13_right_eq : splitChild? row11982Orientation.signs box11982_8_gram7_right 0 0 3 5 (-148802716686863) true = box11982_8_gram13_right := by decide +kernel

private def box11982_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram13_left.bind (run row11982Orientation.signs 32 0xa194a952915292519231935092869651905190416198915240a161702150813091a451a4a183a083a253a05360728170928696b5a875a37582757083827380738753705360527632653232505130))).map Grid.toRows)
private def box11982_8_gram14_run0 : Option (Grid 12) := box11982_8_gram14_run0Rows.map Grid.ofRows
private theorem box11982_8_gram14_run0_eq : (box11982_8_gram13_left.bind (run row11982Orientation.signs 32 0xa194a952915292519231935092869651905190416198915240a161702150813091a451a4a183a083a253a05360728170928696b5a875a37582757083827380738753705360527632653232505130)) = box11982_8_gram14_run0 := by decide +kernel

private def box11982_8_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram14_run0.bind (run row11982Orientation.signs 7 0xa194a95291529251923193509286))).map Grid.toRows)
private def box11982_8_gram14_run32 : Option (Grid 12) := box11982_8_gram14_run32Rows.map Grid.ofRows
private theorem box11982_8_gram14_run32_eq : (box11982_8_gram14_run0.bind (run row11982Orientation.signs 7 0xa194a95291529251923193509286)) = box11982_8_gram14_run32 := by decide +kernel

private theorem box11982_8_gram14_run : box11982_8_gram13_left.bind (run row11982Orientation.signs 39 0xa194a952915292519231935092869651905190416198915240a161702150813091a451a4a183a083a253a05360728170928696b5a875a37582757083827380738753705360527632653232505130) = box11982_8_gram14_run32 :=
  run_from_eq row11982Orientation.signs 32 7 0xa194a952915292519231935092869651905190416198915240a161702150813091a451a4a183a083a253a05360728170928696b5a875a37582757083827380738753705360527632653232505130 box11982_8_gram14_run0_eq (box11982_8_gram14_run32_eq)

def box11982_8_gram14 : Tree 12 := .close 39 0xa194a952915292519231935092869651905190416198915240a161702150813091a451a4a183a083a253a05360728170928696b5a875a37582757083827380738753705360527632653232505130
private theorem box11982_8_gram14_checked : box11982_8_gram14.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram14_run (by decide +kernel)

private def box11982_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram13_right.bind (run row11982Orientation.signs 12 0x51a4a18381709687a98597857085a875a375708382738753))).map Grid.toRows)
private def box11982_8_gram15_run0 : Option (Grid 12) := box11982_8_gram15_run0Rows.map Grid.ofRows
private theorem box11982_8_gram15_run0_eq : (box11982_8_gram13_right.bind (run row11982Orientation.signs 12 0x51a4a18381709687a98597857085a875a375708382738753)) = box11982_8_gram15_run0 := by decide +kernel

private theorem box11982_8_gram15_run : box11982_8_gram13_right.bind (run row11982Orientation.signs 12 0x51a4a18381709687a98597857085a875a375708382738753) = box11982_8_gram15_run0 :=
  box11982_8_gram15_run0_eq

private def box11982_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram15_run0 0 0 0 5 (56267669282795) false).map Grid.toRows)
private def box11982_8_gram15_left : Option (Grid 12) := box11982_8_gram15_leftRows.map Grid.ofRows
private theorem box11982_8_gram15_left_eq : splitChild? row11982Orientation.signs box11982_8_gram15_run0 0 0 0 5 (56267669282795) false = box11982_8_gram15_left := by decide +kernel

private def box11982_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram15_run0 0 0 0 5 (56267669282795) true).map Grid.toRows)
private def box11982_8_gram15_right : Option (Grid 12) := box11982_8_gram15_rightRows.map Grid.ofRows
private theorem box11982_8_gram15_right_eq : splitChild? row11982Orientation.signs box11982_8_gram15_run0 0 0 0 5 (56267669282795) true = box11982_8_gram15_right := by decide +kernel

private theorem box11982_8_gram16_run : box11982_8_gram15_left.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram15_left :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram15_left

private def box11982_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram15_left 0 0 3 5 (-139084368417856) false).map Grid.toRows)
private def box11982_8_gram16_left : Option (Grid 12) := box11982_8_gram16_leftRows.map Grid.ofRows
private theorem box11982_8_gram16_left_eq : splitChild? row11982Orientation.signs box11982_8_gram15_left 0 0 3 5 (-139084368417856) false = box11982_8_gram16_left := by decide +kernel

private def box11982_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram15_left 0 0 3 5 (-139084368417856) true).map Grid.toRows)
private def box11982_8_gram16_right : Option (Grid 12) := box11982_8_gram16_rightRows.map Grid.ofRows
private theorem box11982_8_gram16_right_eq : splitChild? row11982Orientation.signs box11982_8_gram15_left 0 0 3 5 (-139084368417856) true = box11982_8_gram16_right := by decide +kernel

private def box11982_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram16_left.bind (run row11982Orientation.signs 17 0xa1949152927192868276a9859785a87591a451a4a183718387538153815021505130))).map Grid.toRows)
private def box11982_8_gram17_run0 : Option (Grid 12) := box11982_8_gram17_run0Rows.map Grid.ofRows
private theorem box11982_8_gram17_run0_eq : (box11982_8_gram16_left.bind (run row11982Orientation.signs 17 0xa1949152927192868276a9859785a87591a451a4a183718387538153815021505130)) = box11982_8_gram17_run0 := by decide +kernel

private theorem box11982_8_gram17_run : box11982_8_gram16_left.bind (run row11982Orientation.signs 17 0xa1949152927192868276a9859785a87591a451a4a183718387538153815021505130) = box11982_8_gram17_run0 :=
  box11982_8_gram17_run0_eq

def box11982_8_gram17 : Tree 12 := .close 17 0xa1949152927192868276a9859785a87591a451a4a183718387538153815021505130
private theorem box11982_8_gram17_checked : box11982_8_gram17.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram17_run (by decide +kernel)

private def box11982_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram16_right.bind (run row11982Orientation.signs 15 0xa194a183815391522130321092868276a985a87582738753815021505130))).map Grid.toRows)
private def box11982_8_gram18_run0 : Option (Grid 12) := box11982_8_gram18_run0Rows.map Grid.ofRows
private theorem box11982_8_gram18_run0_eq : (box11982_8_gram16_right.bind (run row11982Orientation.signs 15 0xa194a183815391522130321092868276a985a87582738753815021505130)) = box11982_8_gram18_run0 := by decide +kernel

private theorem box11982_8_gram18_run : box11982_8_gram16_right.bind (run row11982Orientation.signs 15 0xa194a183815391522130321092868276a985a87582738753815021505130) = box11982_8_gram18_run0 :=
  box11982_8_gram18_run0_eq

def box11982_8_gram18 : Tree 12 := .close 15 0xa194a183815391522130321092868276a985a87582738753815021505130
private theorem box11982_8_gram18_checked : box11982_8_gram18.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram18_run (by decide +kernel)

def box11982_8_gram16 : Tree 12 := .split 0 0x0 3 5 (-139084368417856) box11982_8_gram17 box11982_8_gram18
private theorem box11982_8_gram16_checked : box11982_8_gram16.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram16_run box11982_8_gram16_left_eq box11982_8_gram16_right_eq box11982_8_gram17_checked box11982_8_gram18_checked

private def box11982_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram15_right.bind (run row11982Orientation.signs 24 0x90529251905192319031215021959085937591a451a4a183915292719721815021509286827691a451a4a18381505130))).map Grid.toRows)
private def box11982_8_gram19_run0 : Option (Grid 12) := box11982_8_gram19_run0Rows.map Grid.ofRows
private theorem box11982_8_gram19_run0_eq : (box11982_8_gram15_right.bind (run row11982Orientation.signs 24 0x90529251905192319031215021959085937591a451a4a183915292719721815021509286827691a451a4a18381505130)) = box11982_8_gram19_run0 := by decide +kernel

private theorem box11982_8_gram19_run : box11982_8_gram15_right.bind (run row11982Orientation.signs 24 0x90529251905192319031215021959085937591a451a4a183915292719721815021509286827691a451a4a18381505130) = box11982_8_gram19_run0 :=
  box11982_8_gram19_run0_eq

def box11982_8_gram19 : Tree 12 := .close 24 0x90529251905192319031215021959085937591a451a4a183915292719721815021509286827691a451a4a18381505130
private theorem box11982_8_gram19_checked : box11982_8_gram19.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram19_run (by decide +kernel)

def box11982_8_gram15 : Tree 12 := .split 12 0x51a4a18381709687a98597857085a875a375708382738753 0 5 (56267669282795) box11982_8_gram16 box11982_8_gram19
private theorem box11982_8_gram15_checked : box11982_8_gram15.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram15_run box11982_8_gram15_left_eq box11982_8_gram15_right_eq box11982_8_gram16_checked box11982_8_gram19_checked

def box11982_8_gram13 : Tree 12 := .split 0 0x0 3 5 (-148802716686863) box11982_8_gram14 box11982_8_gram15
private theorem box11982_8_gram13_checked : box11982_8_gram13.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram13_run box11982_8_gram13_left_eq box11982_8_gram13_right_eq box11982_8_gram14_checked box11982_8_gram15_checked

def box11982_8_gram7 : Tree 12 := .split 0 0x0 0 5 (44922124321227) box11982_8_gram8 box11982_8_gram13
private theorem box11982_8_gram7_checked : box11982_8_gram7.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram7_run box11982_8_gram7_left_eq box11982_8_gram7_right_eq box11982_8_gram8_checked box11982_8_gram13_checked

def box11982_8_gram3 : Tree 12 := .split 0 0x0 3 5 (-168239413224878) box11982_8_gram4 box11982_8_gram7
private theorem box11982_8_gram3_checked : box11982_8_gram3.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram3_run box11982_8_gram3_left_eq box11982_8_gram3_right_eq box11982_8_gram4_checked box11982_8_gram7_checked

private theorem box11982_8_gram20_run : box11982_8_gram2_right.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram2_right :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram2_right

private def box11982_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram2_right 0 0 3 5 (-160298668651842) false).map Grid.toRows)
private def box11982_8_gram20_left : Option (Grid 12) := box11982_8_gram20_leftRows.map Grid.ofRows
private theorem box11982_8_gram20_left_eq : splitChild? row11982Orientation.signs box11982_8_gram2_right 0 0 3 5 (-160298668651842) false = box11982_8_gram20_left := by decide +kernel

private def box11982_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram2_right 0 0 3 5 (-160298668651842) true).map Grid.toRows)
private def box11982_8_gram20_right : Option (Grid 12) := box11982_8_gram20_rightRows.map Grid.ofRows
private theorem box11982_8_gram20_right_eq : splitChild? row11982Orientation.signs box11982_8_gram2_right 0 0 3 5 (-160298668651842) true = box11982_8_gram20_right := by decide +kernel

private def box11982_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram20_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_8_gram21_run0 : Option (Grid 12) := box11982_8_gram21_run0Rows.map Grid.ofRows
private theorem box11982_8_gram21_run0_eq : (box11982_8_gram20_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_8_gram21_run0 := by decide +kernel

private theorem box11982_8_gram21_run : box11982_8_gram20_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_8_gram21_run0 :=
  box11982_8_gram21_run0_eq

def box11982_8_gram21 : Tree 12 := .close 1 0x5130
private theorem box11982_8_gram21_checked : box11982_8_gram21.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram21_run (by decide +kernel)

private def box11982_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053))).map Grid.toRows)
private def box11982_8_gram22_run0 : Option (Grid 12) := box11982_8_gram22_run0Rows.map Grid.ofRows
private theorem box11982_8_gram22_run0_eq : (box11982_8_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053)) = box11982_8_gram22_run0 := by decide +kernel

private theorem box11982_8_gram22_run : box11982_8_gram20_right.bind (run row11982Orientation.signs 4 0x8170968787537053) = box11982_8_gram22_run0 :=
  box11982_8_gram22_run0_eq

private def box11982_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram22_run0 0 0 0 5 (90304304167499) false).map Grid.toRows)
private def box11982_8_gram22_left : Option (Grid 12) := box11982_8_gram22_leftRows.map Grid.ofRows
private theorem box11982_8_gram22_left_eq : splitChild? row11982Orientation.signs box11982_8_gram22_run0 0 0 0 5 (90304304167499) false = box11982_8_gram22_left := by decide +kernel

private def box11982_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram22_run0 0 0 0 5 (90304304167499) true).map Grid.toRows)
private def box11982_8_gram22_right : Option (Grid 12) := box11982_8_gram22_rightRows.map Grid.ofRows
private theorem box11982_8_gram22_right_eq : splitChild? row11982Orientation.signs box11982_8_gram22_run0 0 0 0 5 (90304304167499) true = box11982_8_gram22_right := by decide +kernel

private def box11982_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram22_left.bind (run row11982Orientation.signs 3 0x605265325130))).map Grid.toRows)
private def box11982_8_gram23_run0 : Option (Grid 12) := box11982_8_gram23_run0Rows.map Grid.ofRows
private theorem box11982_8_gram23_run0_eq : (box11982_8_gram22_left.bind (run row11982Orientation.signs 3 0x605265325130)) = box11982_8_gram23_run0 := by decide +kernel

private theorem box11982_8_gram23_run : box11982_8_gram22_left.bind (run row11982Orientation.signs 3 0x605265325130) = box11982_8_gram23_run0 :=
  box11982_8_gram23_run0_eq

private def box11982_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram23_run0 0 0 3 5 (-144832344400345) false).map Grid.toRows)
private def box11982_8_gram23_left : Option (Grid 12) := box11982_8_gram23_leftRows.map Grid.ofRows
private theorem box11982_8_gram23_left_eq : splitChild? row11982Orientation.signs box11982_8_gram23_run0 0 0 3 5 (-144832344400345) false = box11982_8_gram23_left := by decide +kernel

private def box11982_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram23_run0 0 0 3 5 (-144832344400345) true).map Grid.toRows)
private def box11982_8_gram23_right : Option (Grid 12) := box11982_8_gram23_rightRows.map Grid.ofRows
private theorem box11982_8_gram23_right_eq : splitChild? row11982Orientation.signs box11982_8_gram23_run0 0 0 3 5 (-144832344400345) true = box11982_8_gram23_right := by decide +kernel

private def box11982_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram23_left.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_8_gram24_run0 : Option (Grid 12) := box11982_8_gram24_run0Rows.map Grid.ofRows
private theorem box11982_8_gram24_run0_eq : (box11982_8_gram23_left.bind (run row11982Orientation.signs 1 0x5130)) = box11982_8_gram24_run0 := by decide +kernel

private theorem box11982_8_gram24_run : box11982_8_gram23_left.bind (run row11982Orientation.signs 1 0x5130) = box11982_8_gram24_run0 :=
  box11982_8_gram24_run0_eq

def box11982_8_gram24 : Tree 12 := .close 1 0x5130
private theorem box11982_8_gram24_checked : box11982_8_gram24.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram24_run (by decide +kernel)

private def box11982_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram23_right.bind (run row11982Orientation.signs 22 0x6198619791a4a18371839152617021508130968792868276a9859785a875a375518370838273807387537053))).map Grid.toRows)
private def box11982_8_gram25_run0 : Option (Grid 12) := box11982_8_gram25_run0Rows.map Grid.ofRows
private theorem box11982_8_gram25_run0_eq : (box11982_8_gram23_right.bind (run row11982Orientation.signs 22 0x6198619791a4a18371839152617021508130968792868276a9859785a875a375518370838273807387537053)) = box11982_8_gram25_run0 := by decide +kernel

private theorem box11982_8_gram25_run : box11982_8_gram23_right.bind (run row11982Orientation.signs 22 0x6198619791a4a18371839152617021508130968792868276a9859785a875a375518370838273807387537053) = box11982_8_gram25_run0 :=
  box11982_8_gram25_run0_eq

def box11982_8_gram25 : Tree 12 := .close 22 0x6198619791a4a18371839152617021508130968792868276a9859785a875a375518370838273807387537053
private theorem box11982_8_gram25_checked : box11982_8_gram25.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram25_run (by decide +kernel)

def box11982_8_gram23 : Tree 12 := .split 3 0x605265325130 3 5 (-144832344400345) box11982_8_gram24 box11982_8_gram25
private theorem box11982_8_gram23_checked : box11982_8_gram23.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram23_run box11982_8_gram23_left_eq box11982_8_gram23_right_eq box11982_8_gram24_checked box11982_8_gram25_checked

private def box11982_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram22_right.bind (run row11982Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11982_8_gram26_run0 : Option (Grid 12) := box11982_8_gram26_run0Rows.map Grid.ofRows
private theorem box11982_8_gram26_run0_eq : (box11982_8_gram22_right.bind (run row11982Orientation.signs 1 0x5130)) = box11982_8_gram26_run0 := by decide +kernel

private theorem box11982_8_gram26_run : box11982_8_gram22_right.bind (run row11982Orientation.signs 1 0x5130) = box11982_8_gram26_run0 :=
  box11982_8_gram26_run0_eq

def box11982_8_gram26 : Tree 12 := .close 1 0x5130
private theorem box11982_8_gram26_checked : box11982_8_gram26.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram26_run (by decide +kernel)

def box11982_8_gram22 : Tree 12 := .split 4 0x8170968787537053 0 5 (90304304167499) box11982_8_gram23 box11982_8_gram26
private theorem box11982_8_gram22_checked : box11982_8_gram22.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram22_run box11982_8_gram22_left_eq box11982_8_gram22_right_eq box11982_8_gram23_checked box11982_8_gram26_checked

def box11982_8_gram20 : Tree 12 := .split 0 0x0 3 5 (-160298668651842) box11982_8_gram21 box11982_8_gram22
private theorem box11982_8_gram20_checked : box11982_8_gram20.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram20_run box11982_8_gram20_left_eq box11982_8_gram20_right_eq box11982_8_gram21_checked box11982_8_gram22_checked

def box11982_8_gram2 : Tree 12 := .split 0 0x0 0 5 (67613214244363) box11982_8_gram3 box11982_8_gram20
private theorem box11982_8_gram2_checked : box11982_8_gram2.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram2_run box11982_8_gram2_left_eq box11982_8_gram2_right_eq box11982_8_gram3_checked box11982_8_gram20_checked

private def box11982_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram1_right.bind (run row11982Orientation.signs 2 0x93755173))).map Grid.toRows)
private def box11982_8_gram27_run0 : Option (Grid 12) := box11982_8_gram27_run0Rows.map Grid.ofRows
private theorem box11982_8_gram27_run0_eq : (box11982_8_gram1_right.bind (run row11982Orientation.signs 2 0x93755173)) = box11982_8_gram27_run0 := by decide +kernel

private theorem box11982_8_gram27_run : box11982_8_gram1_right.bind (run row11982Orientation.signs 2 0x93755173) = box11982_8_gram27_run0 :=
  box11982_8_gram27_run0_eq

private def box11982_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram27_run0 0 0 0 5 (67613214244363) false).map Grid.toRows)
private def box11982_8_gram27_left : Option (Grid 12) := box11982_8_gram27_leftRows.map Grid.ofRows
private theorem box11982_8_gram27_left_eq : splitChild? row11982Orientation.signs box11982_8_gram27_run0 0 0 0 5 (67613214244363) false = box11982_8_gram27_left := by decide +kernel

private def box11982_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram27_run0 0 0 0 5 (67613214244363) true).map Grid.toRows)
private def box11982_8_gram27_right : Option (Grid 12) := box11982_8_gram27_rightRows.map Grid.ofRows
private theorem box11982_8_gram27_right_eq : splitChild? row11982Orientation.signs box11982_8_gram27_run0 0 0 0 5 (67613214244363) true = box11982_8_gram27_right := by decide +kernel

private theorem box11982_8_gram28_run : box11982_8_gram27_left.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram27_left :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram27_left

private def box11982_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram27_left 0 0 3 5 (-90492627072818) false).map Grid.toRows)
private def box11982_8_gram28_left : Option (Grid 12) := box11982_8_gram28_leftRows.map Grid.ofRows
private theorem box11982_8_gram28_left_eq : splitChild? row11982Orientation.signs box11982_8_gram27_left 0 0 3 5 (-90492627072818) false = box11982_8_gram28_left := by decide +kernel

private def box11982_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram27_left 0 0 3 5 (-90492627072818) true).map Grid.toRows)
private def box11982_8_gram28_right : Option (Grid 12) := box11982_8_gram28_rightRows.map Grid.ofRows
private theorem box11982_8_gram28_right_eq : splitChild? row11982Orientation.signs box11982_8_gram27_left 0 0 3 5 (-90492627072818) true = box11982_8_gram28_right := by decide +kernel

private def box11982_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram28_left.bind (run row11982Orientation.signs 6 0x92b6a95396879385a3758753))).map Grid.toRows)
private def box11982_8_gram29_run0 : Option (Grid 12) := box11982_8_gram29_run0Rows.map Grid.ofRows
private theorem box11982_8_gram29_run0_eq : (box11982_8_gram28_left.bind (run row11982Orientation.signs 6 0x92b6a95396879385a3758753)) = box11982_8_gram29_run0 := by decide +kernel

private theorem box11982_8_gram29_run : box11982_8_gram28_left.bind (run row11982Orientation.signs 6 0x92b6a95396879385a3758753) = box11982_8_gram29_run0 :=
  box11982_8_gram29_run0_eq

private def box11982_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram29_run0 0 0 0 5 (44922124321227) false).map Grid.toRows)
private def box11982_8_gram29_left : Option (Grid 12) := box11982_8_gram29_leftRows.map Grid.ofRows
private theorem box11982_8_gram29_left_eq : splitChild? row11982Orientation.signs box11982_8_gram29_run0 0 0 0 5 (44922124321227) false = box11982_8_gram29_left := by decide +kernel

private def box11982_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram29_run0 0 0 0 5 (44922124321227) true).map Grid.toRows)
private def box11982_8_gram29_right : Option (Grid 12) := box11982_8_gram29_rightRows.map Grid.ofRows
private theorem box11982_8_gram29_right_eq : splitChild? row11982Orientation.signs box11982_8_gram29_run0 0 0 0 5 (44922124321227) true = box11982_8_gram29_right := by decide +kernel

private def box11982_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram29_left.bind (run row11982Orientation.signs 18 0x6321213061203210619891a4a18360729152815021505130518380737053708581755120))).map Grid.toRows)
private def box11982_8_gram30_run0 : Option (Grid 12) := box11982_8_gram30_run0Rows.map Grid.ofRows
private theorem box11982_8_gram30_run0_eq : (box11982_8_gram29_left.bind (run row11982Orientation.signs 18 0x6321213061203210619891a4a18360729152815021505130518380737053708581755120)) = box11982_8_gram30_run0 := by decide +kernel

private theorem box11982_8_gram30_run : box11982_8_gram29_left.bind (run row11982Orientation.signs 18 0x6321213061203210619891a4a18360729152815021505130518380737053708581755120) = box11982_8_gram30_run0 :=
  box11982_8_gram30_run0_eq

def box11982_8_gram30 : Tree 12 := .close 18 0x6321213061203210619891a4a18360729152815021505130518380737053708581755120
private theorem box11982_8_gram30_checked : box11982_8_gram30.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram30_run (by decide +kernel)

private def box11982_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram29_right.bind (run row11982Orientation.signs 1 0x9085))).map Grid.toRows)
private def box11982_8_gram31_run0 : Option (Grid 12) := box11982_8_gram31_run0Rows.map Grid.ofRows
private theorem box11982_8_gram31_run0_eq : (box11982_8_gram29_right.bind (run row11982Orientation.signs 1 0x9085)) = box11982_8_gram31_run0 := by decide +kernel

private theorem box11982_8_gram31_run : box11982_8_gram29_right.bind (run row11982Orientation.signs 1 0x9085) = box11982_8_gram31_run0 :=
  box11982_8_gram31_run0_eq

private def box11982_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram31_run0 0 0 3 5 (-109929323610833) false).map Grid.toRows)
private def box11982_8_gram31_left : Option (Grid 12) := box11982_8_gram31_leftRows.map Grid.ofRows
private theorem box11982_8_gram31_left_eq : splitChild? row11982Orientation.signs box11982_8_gram31_run0 0 0 3 5 (-109929323610833) false = box11982_8_gram31_left := by decide +kernel

private def box11982_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram31_run0 0 0 3 5 (-109929323610833) true).map Grid.toRows)
private def box11982_8_gram31_right : Option (Grid 12) := box11982_8_gram31_rightRows.map Grid.ofRows
private theorem box11982_8_gram31_right_eq : splitChild? row11982Orientation.signs box11982_8_gram31_run0 0 0 3 5 (-109929323610833) true = box11982_8_gram31_right := by decide +kernel

private def box11982_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram31_left.bind (run row11982Orientation.signs 16 0x927191a4a18351839172817070327285a9538276978593857085a875a3758753))).map Grid.toRows)
private def box11982_8_gram32_run0 : Option (Grid 12) := box11982_8_gram32_run0Rows.map Grid.ofRows
private theorem box11982_8_gram32_run0_eq : (box11982_8_gram31_left.bind (run row11982Orientation.signs 16 0x927191a4a18351839172817070327285a9538276978593857085a875a3758753)) = box11982_8_gram32_run0 := by decide +kernel

private theorem box11982_8_gram32_run : box11982_8_gram31_left.bind (run row11982Orientation.signs 16 0x927191a4a18351839172817070327285a9538276978593857085a875a3758753) = box11982_8_gram32_run0 :=
  box11982_8_gram32_run0_eq

private def box11982_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram32_run0 0 0 0 5 (56267669282795) false).map Grid.toRows)
private def box11982_8_gram32_left : Option (Grid 12) := box11982_8_gram32_leftRows.map Grid.ofRows
private theorem box11982_8_gram32_left_eq : splitChild? row11982Orientation.signs box11982_8_gram32_run0 0 0 0 5 (56267669282795) false = box11982_8_gram32_left := by decide +kernel

private def box11982_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram32_run0 0 0 0 5 (56267669282795) true).map Grid.toRows)
private def box11982_8_gram32_right : Option (Grid 12) := box11982_8_gram32_rightRows.map Grid.ofRows
private theorem box11982_8_gram32_right_eq : splitChild? row11982Orientation.signs box11982_8_gram32_run0 0 0 0 5 (56267669282795) true = box11982_8_gram32_right := by decide +kernel

private def box11982_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram32_left.bind (run row11982Orientation.signs 6 0xa194a1839152815021505130))).map Grid.toRows)
private def box11982_8_gram33_run0 : Option (Grid 12) := box11982_8_gram33_run0Rows.map Grid.ofRows
private theorem box11982_8_gram33_run0_eq : (box11982_8_gram32_left.bind (run row11982Orientation.signs 6 0xa194a1839152815021505130)) = box11982_8_gram33_run0 := by decide +kernel

private theorem box11982_8_gram33_run : box11982_8_gram32_left.bind (run row11982Orientation.signs 6 0xa194a1839152815021505130) = box11982_8_gram33_run0 :=
  box11982_8_gram33_run0_eq

def box11982_8_gram33 : Tree 12 := .close 6 0xa194a1839152815021505130
private theorem box11982_8_gram33_checked : box11982_8_gram33.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram33_run (by decide +kernel)

private def box11982_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram32_right.bind (run row11982Orientation.signs 13 0x923193212130321021979286728591a4a1838170825070858053))).map Grid.toRows)
private def box11982_8_gram34_run0 : Option (Grid 12) := box11982_8_gram34_run0Rows.map Grid.ofRows
private theorem box11982_8_gram34_run0_eq : (box11982_8_gram32_right.bind (run row11982Orientation.signs 13 0x923193212130321021979286728591a4a1838170825070858053)) = box11982_8_gram34_run0 := by decide +kernel

private theorem box11982_8_gram34_run : box11982_8_gram32_right.bind (run row11982Orientation.signs 13 0x923193212130321021979286728591a4a1838170825070858053) = box11982_8_gram34_run0 :=
  box11982_8_gram34_run0_eq

def box11982_8_gram34 : Tree 12 := .close 13 0x923193212130321021979286728591a4a1838170825070858053
private theorem box11982_8_gram34_checked : box11982_8_gram34.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram34_run (by decide +kernel)

def box11982_8_gram32 : Tree 12 := .split 16 0x927191a4a18351839172817070327285a9538276978593857085a875a3758753 0 5 (56267669282795) box11982_8_gram33 box11982_8_gram34
private theorem box11982_8_gram32_checked : box11982_8_gram32.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram32_run box11982_8_gram32_left_eq box11982_8_gram32_right_eq box11982_8_gram33_checked box11982_8_gram34_checked

private def box11982_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram31_right.bind (run row11982Orientation.signs 32 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a95370536072825065b9968782767085a3759375936565738753))).map Grid.toRows)
private def box11982_8_gram35_run0 : Option (Grid 12) := box11982_8_gram35_run0Rows.map Grid.ofRows
private theorem box11982_8_gram35_run0_eq : (box11982_8_gram31_right.bind (run row11982Orientation.signs 32 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a95370536072825065b9968782767085a3759375936565738753)) = box11982_8_gram35_run0 := by decide +kernel

private theorem box11982_8_gram35_run : box11982_8_gram31_right.bind (run row11982Orientation.signs 32 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a95370536072825065b9968782767085a3759375936565738753) = box11982_8_gram35_run0 :=
  box11982_8_gram35_run0_eq

def box11982_8_gram35 : Tree 12 := .close 32 0x932193509150215051302130512032102197908797869286908676857285906591a4a1738073a95370536072825065b9968782767085a3759375936565738753
private theorem box11982_8_gram35_checked : box11982_8_gram35.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram35_run (by decide +kernel)

def box11982_8_gram31 : Tree 12 := .split 1 0x9085 3 5 (-109929323610833) box11982_8_gram32 box11982_8_gram35
private theorem box11982_8_gram31_checked : box11982_8_gram31.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram31_run box11982_8_gram31_left_eq box11982_8_gram31_right_eq box11982_8_gram32_checked box11982_8_gram35_checked

def box11982_8_gram29 : Tree 12 := .split 6 0x92b6a95396879385a3758753 0 5 (44922124321227) box11982_8_gram30 box11982_8_gram31
private theorem box11982_8_gram29_checked : box11982_8_gram29.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram29_run box11982_8_gram29_left_eq box11982_8_gram29_right_eq box11982_8_gram30_checked box11982_8_gram31_checked

private def box11982_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram28_right.bind (run row11982Orientation.signs 4 0x9786768565838753))).map Grid.toRows)
private def box11982_8_gram36_run0 : Option (Grid 12) := box11982_8_gram36_run0Rows.map Grid.ofRows
private theorem box11982_8_gram36_run0_eq : (box11982_8_gram28_right.bind (run row11982Orientation.signs 4 0x9786768565838753)) = box11982_8_gram36_run0 := by decide +kernel

private theorem box11982_8_gram36_run : box11982_8_gram28_right.bind (run row11982Orientation.signs 4 0x9786768565838753) = box11982_8_gram36_run0 :=
  box11982_8_gram36_run0_eq

def box11982_8_gram36 : Tree 12 := .close 4 0x9786768565838753
private theorem box11982_8_gram36_checked : box11982_8_gram36.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram36_run (by decide +kernel)

def box11982_8_gram28 : Tree 12 := .split 0 0x0 3 5 (-90492627072818) box11982_8_gram29 box11982_8_gram36
private theorem box11982_8_gram28_checked : box11982_8_gram28.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram28_run box11982_8_gram28_left_eq box11982_8_gram28_right_eq box11982_8_gram29_checked box11982_8_gram36_checked

private theorem box11982_8_gram37_run : box11982_8_gram27_right.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram27_right :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram27_right

private def box11982_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram27_right 0 0 3 5 (-90492627072818) false).map Grid.toRows)
private def box11982_8_gram37_left : Option (Grid 12) := box11982_8_gram37_leftRows.map Grid.ofRows
private theorem box11982_8_gram37_left_eq : splitChild? row11982Orientation.signs box11982_8_gram27_right 0 0 3 5 (-90492627072818) false = box11982_8_gram37_left := by decide +kernel

private def box11982_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram27_right 0 0 3 5 (-90492627072818) true).map Grid.toRows)
private def box11982_8_gram37_right : Option (Grid 12) := box11982_8_gram37_rightRows.map Grid.ofRows
private theorem box11982_8_gram37_right_eq : splitChild? row11982Orientation.signs box11982_8_gram27_right 0 0 3 5 (-90492627072818) true = box11982_8_gram37_right := by decide +kernel

private def box11982_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram37_left.bind (run row11982Orientation.signs 3 0x92b696878753))).map Grid.toRows)
private def box11982_8_gram38_run0 : Option (Grid 12) := box11982_8_gram38_run0Rows.map Grid.ofRows
private theorem box11982_8_gram38_run0_eq : (box11982_8_gram37_left.bind (run row11982Orientation.signs 3 0x92b696878753)) = box11982_8_gram38_run0 := by decide +kernel

private theorem box11982_8_gram38_run : box11982_8_gram37_left.bind (run row11982Orientation.signs 3 0x92b696878753) = box11982_8_gram38_run0 :=
  box11982_8_gram38_run0_eq

private def box11982_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram38_run0 0 0 0 5 (90304304167499) false).map Grid.toRows)
private def box11982_8_gram38_left : Option (Grid 12) := box11982_8_gram38_leftRows.map Grid.ofRows
private theorem box11982_8_gram38_left_eq : splitChild? row11982Orientation.signs box11982_8_gram38_run0 0 0 0 5 (90304304167499) false = box11982_8_gram38_left := by decide +kernel

private def box11982_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram38_run0 0 0 0 5 (90304304167499) true).map Grid.toRows)
private def box11982_8_gram38_right : Option (Grid 12) := box11982_8_gram38_rightRows.map Grid.ofRows
private theorem box11982_8_gram38_right_eq : splitChild? row11982Orientation.signs box11982_8_gram38_run0 0 0 0 5 (90304304167499) true = box11982_8_gram38_right := by decide +kernel

private theorem box11982_8_gram39_run : box11982_8_gram38_left.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram38_left :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram38_left

private def box11982_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram38_left 0 0 3 5 (-109929323610833) false).map Grid.toRows)
private def box11982_8_gram39_left : Option (Grid 12) := box11982_8_gram39_leftRows.map Grid.ofRows
private theorem box11982_8_gram39_left_eq : splitChild? row11982Orientation.signs box11982_8_gram38_left 0 0 3 5 (-109929323610833) false = box11982_8_gram39_left := by decide +kernel

private def box11982_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram38_left 0 0 3 5 (-109929323610833) true).map Grid.toRows)
private def box11982_8_gram39_right : Option (Grid 12) := box11982_8_gram39_rightRows.map Grid.ofRows
private theorem box11982_8_gram39_right_eq : splitChild? row11982Orientation.signs box11982_8_gram38_left 0 0 3 5 (-109929323610833) true = box11982_8_gram39_right := by decide +kernel

private def box11982_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram39_left.bind (run row11982Orientation.signs 20 0x9231932121303210219791a4a183a953917281709286827697859385a875a3757083827387537053))).map Grid.toRows)
private def box11982_8_gram40_run0 : Option (Grid 12) := box11982_8_gram40_run0Rows.map Grid.ofRows
private theorem box11982_8_gram40_run0_eq : (box11982_8_gram39_left.bind (run row11982Orientation.signs 20 0x9231932121303210219791a4a183a953917281709286827697859385a875a3757083827387537053)) = box11982_8_gram40_run0 := by decide +kernel

private theorem box11982_8_gram40_run : box11982_8_gram39_left.bind (run row11982Orientation.signs 20 0x9231932121303210219791a4a183a953917281709286827697859385a875a3757083827387537053) = box11982_8_gram40_run0 :=
  box11982_8_gram40_run0_eq

def box11982_8_gram40 : Tree 12 := .close 20 0x9231932121303210219791a4a183a953917281709286827697859385a875a3757083827387537053
private theorem box11982_8_gram40_checked : box11982_8_gram40.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram40_run (by decide +kernel)

private def box11982_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram39_right.bind (run row11982Orientation.signs 21 0xa051a0315120219797869286728591a4a194a173a953a053917276989687827697859385a37593758753))).map Grid.toRows)
private def box11982_8_gram41_run0 : Option (Grid 12) := box11982_8_gram41_run0Rows.map Grid.ofRows
private theorem box11982_8_gram41_run0_eq : (box11982_8_gram39_right.bind (run row11982Orientation.signs 21 0xa051a0315120219797869286728591a4a194a173a953a053917276989687827697859385a37593758753)) = box11982_8_gram41_run0 := by decide +kernel

private theorem box11982_8_gram41_run : box11982_8_gram39_right.bind (run row11982Orientation.signs 21 0xa051a0315120219797869286728591a4a194a173a953a053917276989687827697859385a37593758753) = box11982_8_gram41_run0 :=
  box11982_8_gram41_run0_eq

def box11982_8_gram41 : Tree 12 := .close 21 0xa051a0315120219797869286728591a4a194a173a953a053917276989687827697859385a37593758753
private theorem box11982_8_gram41_checked : box11982_8_gram41.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram41_run (by decide +kernel)

def box11982_8_gram39 : Tree 12 := .split 0 0x0 3 5 (-109929323610833) box11982_8_gram40 box11982_8_gram41
private theorem box11982_8_gram39_checked : box11982_8_gram39.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram39_run box11982_8_gram39_left_eq box11982_8_gram39_right_eq box11982_8_gram40_checked box11982_8_gram41_checked

private theorem box11982_8_gram42_run : box11982_8_gram38_right.bind (run row11982Orientation.signs 0 0x0) = box11982_8_gram38_right :=
  run_from_zero row11982Orientation.signs 0 box11982_8_gram38_right

private def box11982_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram38_right 0 0 3 5 (-109929323610833) false).map Grid.toRows)
private def box11982_8_gram42_left : Option (Grid 12) := box11982_8_gram42_leftRows.map Grid.ofRows
private theorem box11982_8_gram42_left_eq : splitChild? row11982Orientation.signs box11982_8_gram38_right 0 0 3 5 (-109929323610833) false = box11982_8_gram42_left := by decide +kernel

private def box11982_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11982Orientation.signs box11982_8_gram38_right 0 0 3 5 (-109929323610833) true).map Grid.toRows)
private def box11982_8_gram42_right : Option (Grid 12) := box11982_8_gram42_rightRows.map Grid.ofRows
private theorem box11982_8_gram42_right_eq : splitChild? row11982Orientation.signs box11982_8_gram38_right 0 0 3 5 (-109929323610833) true = box11982_8_gram42_right := by decide +kernel

private def box11982_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram42_left.bind (run row11982Orientation.signs 19 0x21979286728591a4a1837183a95381538170827697859385a875a37582738753705321505130))).map Grid.toRows)
private def box11982_8_gram43_run0 : Option (Grid 12) := box11982_8_gram43_run0Rows.map Grid.ofRows
private theorem box11982_8_gram43_run0_eq : (box11982_8_gram42_left.bind (run row11982Orientation.signs 19 0x21979286728591a4a1837183a95381538170827697859385a875a37582738753705321505130)) = box11982_8_gram43_run0 := by decide +kernel

private theorem box11982_8_gram43_run : box11982_8_gram42_left.bind (run row11982Orientation.signs 19 0x21979286728591a4a1837183a95381538170827697859385a875a37582738753705321505130) = box11982_8_gram43_run0 :=
  box11982_8_gram43_run0_eq

def box11982_8_gram43 : Tree 12 := .close 19 0x21979286728591a4a1837183a95381538170827697859385a875a37582738753705321505130
private theorem box11982_8_gram43_checked : box11982_8_gram43.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box11982_8_gram43_run (by decide +kernel)

private def box11982_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053))).map Grid.toRows)
private def box11982_8_gram44_run0 : Option (Grid 12) := box11982_8_gram44_run0Rows.map Grid.ofRows
private theorem box11982_8_gram44_run0_eq : (box11982_8_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053)) = box11982_8_gram44_run0 := by decide +kernel

private theorem box11982_8_gram44_run : box11982_8_gram42_right.bind (run row11982Orientation.signs 12 0xa194a183a9539172817097859385a875a375937587537053) = box11982_8_gram44_run0 :=
  box11982_8_gram44_run0_eq

def box11982_8_gram44 : Tree 12 := .close 12 0xa194a183a9539172817097859385a875a375937587537053
private theorem box11982_8_gram44_checked : box11982_8_gram44.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram44_run (by decide +kernel)

def box11982_8_gram42 : Tree 12 := .split 0 0x0 3 5 (-109929323610833) box11982_8_gram43 box11982_8_gram44
private theorem box11982_8_gram42_checked : box11982_8_gram42.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram42_run box11982_8_gram42_left_eq box11982_8_gram42_right_eq box11982_8_gram43_checked box11982_8_gram44_checked

def box11982_8_gram38 : Tree 12 := .split 3 0x92b696878753 0 5 (90304304167499) box11982_8_gram39 box11982_8_gram42
private theorem box11982_8_gram38_checked : box11982_8_gram38.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram38_run box11982_8_gram38_left_eq box11982_8_gram38_right_eq box11982_8_gram39_checked box11982_8_gram42_checked

private def box11982_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram37_right.bind (run row11982Orientation.signs 4 0x9786768565838753))).map Grid.toRows)
private def box11982_8_gram45_run0 : Option (Grid 12) := box11982_8_gram45_run0Rows.map Grid.ofRows
private theorem box11982_8_gram45_run0_eq : (box11982_8_gram37_right.bind (run row11982Orientation.signs 4 0x9786768565838753)) = box11982_8_gram45_run0 := by decide +kernel

private theorem box11982_8_gram45_run : box11982_8_gram37_right.bind (run row11982Orientation.signs 4 0x9786768565838753) = box11982_8_gram45_run0 :=
  box11982_8_gram45_run0_eq

def box11982_8_gram45 : Tree 12 := .close 4 0x9786768565838753
private theorem box11982_8_gram45_checked : box11982_8_gram45.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram45_run (by decide +kernel)

def box11982_8_gram37 : Tree 12 := .split 0 0x0 3 5 (-90492627072818) box11982_8_gram38 box11982_8_gram45
private theorem box11982_8_gram37_checked : box11982_8_gram37.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram37_run box11982_8_gram37_left_eq box11982_8_gram37_right_eq box11982_8_gram38_checked box11982_8_gram45_checked

def box11982_8_gram27 : Tree 12 := .split 2 0x93755173 0 5 (67613214244363) box11982_8_gram28 box11982_8_gram37
private theorem box11982_8_gram27_checked : box11982_8_gram27.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box11982_8_gram27_run box11982_8_gram27_left_eq box11982_8_gram27_right_eq box11982_8_gram28_checked box11982_8_gram37_checked

def box11982_8_gram1 : Tree 12 := .split 0 0x0 3 5 (-129366020148848) box11982_8_gram2 box11982_8_gram27
private theorem box11982_8_gram1_checked : box11982_8_gram1.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box11982_8_gram1_run box11982_8_gram1_left_eq box11982_8_gram1_right_eq box11982_8_gram2_checked box11982_8_gram27_checked

private def box11982_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram0_right.bind (run row11982Orientation.signs 32 0x6198619791a4a9839783a1838163968093809170975061305097908670959172905260529780968792b6907696b57095978590859375907550626052658087505320))).map Grid.toRows)
private def box11982_8_gram46_run0 : Option (Grid 12) := box11982_8_gram46_run0Rows.map Grid.ofRows
private theorem box11982_8_gram46_run0_eq : (box11982_8_gram0_right.bind (run row11982Orientation.signs 32 0x6198619791a4a9839783a1838163968093809170975061305097908670959172905260529780968792b6907696b57095978590859375907550626052658087505320)) = box11982_8_gram46_run0 := by decide +kernel

private def box11982_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11982_8_gram46_run0.bind (run row11982Orientation.signs 1 0x6198))).map Grid.toRows)
private def box11982_8_gram46_run32 : Option (Grid 12) := box11982_8_gram46_run32Rows.map Grid.ofRows
private theorem box11982_8_gram46_run32_eq : (box11982_8_gram46_run0.bind (run row11982Orientation.signs 1 0x6198)) = box11982_8_gram46_run32 := by decide +kernel

private theorem box11982_8_gram46_run : box11982_8_gram0_right.bind (run row11982Orientation.signs 33 0x6198619791a4a9839783a1838163968093809170975061305097908670959172905260529780968792b6907696b57095978590859375907550626052658087505320) = box11982_8_gram46_run32 :=
  run_from_eq row11982Orientation.signs 32 1 0x6198619791a4a9839783a1838163968093809170975061305097908670959172905260529780968792b6907696b57095978590859375907550626052658087505320 box11982_8_gram46_run0_eq (box11982_8_gram46_run32_eq)

def box11982_8_gram46 : Tree 12 := .close 33 0x6198619791a4a9839783a1838163968093809170975061305097908670959172905260529780968792b6907696b57095978590859375907550626052658087505320
private theorem box11982_8_gram46_checked : box11982_8_gram46.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box11982_8_gram46_run (by decide +kernel)

def box11982_8_gram0 : Tree 12 := .split 19 0x60322130b276327692b5b2637063b372607250727632327676327032613053a8327676323270 0 5 (112995394090635) box11982_8_gram1 box11982_8_gram46
private theorem box11982_8_gram0_checked : box11982_8_gram0.checkToFrom row11982Orientation.signs (fun _ => false) box11982_8_start = true :=
  Tree.checkToFrom_split_eq box11982_8_gram0_run box11982_8_gram0_left_eq box11982_8_gram0_right_eq box11982_8_gram1_checked box11982_8_gram46_checked

def box11982_8 : CoherenceTree 12 := .box box11982_8_gram0

theorem box11982_8_checked : box11982_8.withAngles row11982Pattern row11982Orientation.signs row11982Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11982Pattern) (s := row11982Orientation.signs) (cuts := row11982Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box11982_8_gram0)
    box11982_8_start_eq box11982_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
