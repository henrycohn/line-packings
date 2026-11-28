module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part120.Row27739Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27739 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27739_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27739Pattern row27739Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27739_12_start : Option (Grid 12) := box27739_12_startRows.map Grid.ofRows
private theorem box27739_12_start_eq : (some (angleStart row27739Pattern row27739Cuts (208221114021707, 208590549928640))) = box27739_12_start := by decide +kernel

private def box27739_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_start.bind (run row27739Orientation.signs 13 0x705450212150321050212150a8b4b184857184714371a0518541))).map Grid.toRows)
private def box27739_12_gram0_run0 : Option (Grid 12) := box27739_12_gram0_run0Rows.map Grid.ofRows
private theorem box27739_12_gram0_run0_eq : (box27739_12_start.bind (run row27739Orientation.signs 13 0x705450212150321050212150a8b4b184857184714371a0518541)) = box27739_12_gram0_run0 := by decide +kernel

private theorem box27739_12_gram0_run : box27739_12_start.bind (run row27739Orientation.signs 13 0x705450212150321050212150a8b4b184857184714371a0518541) = box27739_12_gram0_run0 :=
  box27739_12_gram0_run0_eq

private def box27739_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram0_run0 0 0 0 7 (94945498606503) false).map Grid.toRows)
private def box27739_12_gram0_left : Option (Grid 12) := box27739_12_gram0_leftRows.map Grid.ofRows
private theorem box27739_12_gram0_left_eq : splitChild? row27739Orientation.signs box27739_12_gram0_run0 0 0 0 7 (94945498606503) false = box27739_12_gram0_left := by decide +kernel

private def box27739_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram0_run0 0 0 0 7 (94945498606503) true).map Grid.toRows)
private def box27739_12_gram0_right : Option (Grid 12) := box27739_12_gram0_rightRows.map Grid.ofRows
private theorem box27739_12_gram0_right_eq : splitChild? row27739Orientation.signs box27739_12_gram0_run0 0 0 0 7 (94945498606503) true = box27739_12_gram0_right := by decide +kernel

private def box27739_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram0_left.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051502132702170435095407310531070514051502121305210507142513270213073103210b3975074705440717051502132702130731050747054407132707310))).map Grid.toRows)
private def box27739_12_gram1_run0 : Option (Grid 12) := box27739_12_gram1_run0Rows.map Grid.ofRows
private theorem box27739_12_gram1_run0_eq : (box27739_12_gram0_left.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051502132702170435095407310531070514051502121305210507142513270213073103210b3975074705440717051502132702130731050747054407132707310)) = box27739_12_gram1_run0 := by decide +kernel

private def box27739_12_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram1_run0.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051))).map Grid.toRows)
private def box27739_12_gram1_run32 : Option (Grid 12) := box27739_12_gram1_run32Rows.map Grid.ofRows
private theorem box27739_12_gram1_run32_eq : (box27739_12_gram1_run0.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051)) = box27739_12_gram1_run32 := by decide +kernel

private def box27739_12_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram1_run32.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b08491748073905370514051502132709740))).map Grid.toRows)
private def box27739_12_gram1_run64 : Option (Grid 12) := box27739_12_gram1_run64Rows.map Grid.ofRows
private theorem box27739_12_gram1_run64_eq : (box27739_12_gram1_run32.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b08491748073905370514051502132709740)) = box27739_12_gram1_run64 := by decide +kernel

private def box27739_12_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram1_run64.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b6215021327095402130))).map Grid.toRows)
private def box27739_12_gram1_run96 : Option (Grid 12) := box27739_12_gram1_run96Rows.map Grid.ofRows
private theorem box27739_12_gram1_run96_eq : (box27739_12_gram1_run64.bind (run row27739Orientation.signs 32 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b6215021327095402130)) = box27739_12_gram1_run96 := by decide +kernel

private def box27739_12_gram1_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram1_run96.bind (run row27739Orientation.signs 2 0xb296b184))).map Grid.toRows)
private def box27739_12_gram1_run128 : Option (Grid 12) := box27739_12_gram1_run128Rows.map Grid.ofRows
private theorem box27739_12_gram1_run128_eq : (box27739_12_gram1_run96.bind (run row27739Orientation.signs 2 0xb296b184)) = box27739_12_gram1_run128 := by decide +kernel

private theorem box27739_12_gram1_run : box27739_12_gram0_left.bind (run row27739Orientation.signs 130 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051502132702170435095407310531070514051502121305210507142513270213073103210b3975074705440717051502132702130731050747054407132707310) = box27739_12_gram1_run128 :=
  run_from_eq row27739Orientation.signs 32 98 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051502132702170435095407310531070514051502121305210507142513270213073103210b3975074705440717051502132702130731050747054407132707310 box27739_12_gram1_run0_eq (run_from_eq row27739Orientation.signs 32 66 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051 box27739_12_gram1_run32_eq (run_from_eq row27739Orientation.signs 32 34 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b08491748073905370514051502132709740 box27739_12_gram1_run64_eq (run_from_eq row27739Orientation.signs 32 2 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b6215021327095402130 box27739_12_gram1_run96_eq (box27739_12_gram1_run128_eq))))

private def box27739_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram1_run128 0 0 0 7 (81187252915180) false).map Grid.toRows)
private def box27739_12_gram1_left : Option (Grid 12) := box27739_12_gram1_leftRows.map Grid.ofRows
private theorem box27739_12_gram1_left_eq : splitChild? row27739Orientation.signs box27739_12_gram1_run128 0 0 0 7 (81187252915180) false = box27739_12_gram1_left := by decide +kernel

private def box27739_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram1_run128 0 0 0 7 (81187252915180) true).map Grid.toRows)
private def box27739_12_gram1_right : Option (Grid 12) := box27739_12_gram1_rightRows.map Grid.ofRows
private theorem box27739_12_gram1_right_eq : splitChild? row27739Orientation.signs box27739_12_gram1_run128 0 0 0 7 (81187252915180) true = box27739_12_gram1_right := by decide +kernel

private def box27739_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram1_left.bind (run row27739Orientation.signs 3 0x703173207310))).map Grid.toRows)
private def box27739_12_gram2_run0 : Option (Grid 12) := box27739_12_gram2_run0Rows.map Grid.ofRows
private theorem box27739_12_gram2_run0_eq : (box27739_12_gram1_left.bind (run row27739Orientation.signs 3 0x703173207310)) = box27739_12_gram2_run0 := by decide +kernel

private theorem box27739_12_gram2_run : box27739_12_gram1_left.bind (run row27739Orientation.signs 3 0x703173207310) = box27739_12_gram2_run0 :=
  box27739_12_gram2_run0_eq

def box27739_12_gram2 : Tree 12 := .close 3 0x703173207310
private theorem box27739_12_gram2_checked : box27739_12_gram2.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box27739_12_gram2_run (by decide +kernel)

private def box27739_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram1_right.bind (run row27739Orientation.signs 23 0x84b282b1b28184718271427121303210b187b2969253b152813282715271b721b621327021709540731053103210))).map Grid.toRows)
private def box27739_12_gram3_run0 : Option (Grid 12) := box27739_12_gram3_run0Rows.map Grid.ofRows
private theorem box27739_12_gram3_run0_eq : (box27739_12_gram1_right.bind (run row27739Orientation.signs 23 0x84b282b1b28184718271427121303210b187b2969253b152813282715271b721b621327021709540731053103210)) = box27739_12_gram3_run0 := by decide +kernel

private theorem box27739_12_gram3_run : box27739_12_gram1_right.bind (run row27739Orientation.signs 23 0x84b282b1b28184718271427121303210b187b2969253b152813282715271b721b621327021709540731053103210) = box27739_12_gram3_run0 :=
  box27739_12_gram3_run0_eq

def box27739_12_gram3 : Tree 12 := .close 23 0x84b282b1b28184718271427121303210b187b2969253b152813282715271b721b621327021709540731053103210
private theorem box27739_12_gram3_checked : box27739_12_gram3.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27739_12_gram3_run (by decide +kernel)

def box27739_12_gram1 : Tree 12 := .split 130 0xb296b184b593819392539053b3524051b62150213270984095402130731053103210b2969875b284b59380739253905380328271427170514051b62150213270954021307320731053103210b296b284b18492539053615282714271705140515021327095402130b1407310531032106197b084917480739053705140515021327097409540b34021307320731053103210b695b28143718271705140515021b2903270b740b5409540b140213073103210b0a4b094b084a084b0838073905370514051502132702170435095407310531070514051502121305210507142513270213073103210b3975074705440717051502132702130731050747054407132707310 0 7 (81187252915180) box27739_12_gram2 box27739_12_gram3
private theorem box27739_12_gram1_checked : box27739_12_gram1.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27739_12_gram1_run box27739_12_gram1_left_eq box27739_12_gram1_right_eq box27739_12_gram2_checked box27739_12_gram3_checked

private def box27739_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram0_right.bind (run row27739Orientation.signs 7 0xb384705476534031435080715071))).map Grid.toRows)
private def box27739_12_gram4_run0 : Option (Grid 12) := box27739_12_gram4_run0Rows.map Grid.ofRows
private theorem box27739_12_gram4_run0_eq : (box27739_12_gram0_right.bind (run row27739Orientation.signs 7 0xb384705476534031435080715071)) = box27739_12_gram4_run0 := by decide +kernel

private theorem box27739_12_gram4_run : box27739_12_gram0_right.bind (run row27739Orientation.signs 7 0xb384705476534031435080715071) = box27739_12_gram4_run0 :=
  box27739_12_gram4_run0_eq

private def box27739_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram4_run0 0 0 0 7 (127865401253173) false).map Grid.toRows)
private def box27739_12_gram4_left : Option (Grid 12) := box27739_12_gram4_leftRows.map Grid.ofRows
private theorem box27739_12_gram4_left_eq : splitChild? row27739Orientation.signs box27739_12_gram4_run0 0 0 0 7 (127865401253173) false = box27739_12_gram4_left := by decide +kernel

private def box27739_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram4_run0 0 0 0 7 (127865401253173) true).map Grid.toRows)
private def box27739_12_gram4_right : Option (Grid 12) := box27739_12_gram4_rightRows.map Grid.ofRows
private theorem box27739_12_gram4_right_eq : splitChild? row27739Orientation.signs box27739_12_gram4_run0 0 0 0 7 (127865401253173) true = box27739_12_gram4_right := by decide +kernel

private theorem box27739_12_gram5_run : box27739_12_gram4_left.bind (run row27739Orientation.signs 0 0x0) = box27739_12_gram4_left :=
  run_from_zero row27739Orientation.signs 0 box27739_12_gram4_left

private def box27739_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram4_left 0 0 0 7 (111405449929838) false).map Grid.toRows)
private def box27739_12_gram5_left : Option (Grid 12) := box27739_12_gram5_leftRows.map Grid.ofRows
private theorem box27739_12_gram5_left_eq : splitChild? row27739Orientation.signs box27739_12_gram4_left 0 0 0 7 (111405449929838) false = box27739_12_gram5_left := by decide +kernel

private def box27739_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram4_left 0 0 0 7 (111405449929838) true).map Grid.toRows)
private def box27739_12_gram5_right : Option (Grid 12) := box27739_12_gram5_rightRows.map Grid.ofRows
private theorem box27739_12_gram5_right_eq : splitChild? row27739Orientation.signs box27739_12_gram4_left 0 0 0 7 (111405449929838) true = box27739_12_gram5_right := by decide +kernel

private def box27739_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram5_left.bind (run row27739Orientation.signs 32 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340905376219540531090536152b28182715271427150715341b290b1702170435095402130b6a4b0a4b084a0845074b08361738073425390534371407132707310))).map Grid.toRows)
private def box27739_12_gram6_run0 : Option (Grid 12) := box27739_12_gram6_run0Rows.map Grid.ofRows
private theorem box27739_12_gram6_run0_eq : (box27739_12_gram5_left.bind (run row27739Orientation.signs 32 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340905376219540531090536152b28182715271427150715341b290b1702170435095402130b6a4b0a4b084a0845074b08361738073425390534371407132707310)) = box27739_12_gram6_run0 := by decide +kernel

private def box27739_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram6_run0.bind (run row27739Orientation.signs 25 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340))).map Grid.toRows)
private def box27739_12_gram6_run32 : Option (Grid 12) := box27739_12_gram6_run32Rows.map Grid.ofRows
private theorem box27739_12_gram6_run32_eq : (box27739_12_gram6_run0.bind (run row27739Orientation.signs 25 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340)) = box27739_12_gram6_run32 := by decide +kernel

private theorem box27739_12_gram6_run : box27739_12_gram5_left.bind (run row27739Orientation.signs 57 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340905376219540531090536152b28182715271427150715341b290b1702170435095402130b6a4b0a4b084a0845074b08361738073425390534371407132707310) = box27739_12_gram6_run32 :=
  run_from_eq row27739Orientation.signs 32 25 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340905376219540531090536152b28182715271427150715341b290b1702170435095402130b6a4b0a4b084a0845074b08361738073425390534371407132707310 box27739_12_gram6_run0_eq (box27739_12_gram6_run32_eq)

private def box27739_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram6_run32 0 0 0 7 (103175474268170) false).map Grid.toRows)
private def box27739_12_gram6_left : Option (Grid 12) := box27739_12_gram6_leftRows.map Grid.ofRows
private theorem box27739_12_gram6_left_eq : splitChild? row27739Orientation.signs box27739_12_gram6_run32 0 0 0 7 (103175474268170) false = box27739_12_gram6_left := by decide +kernel

private def box27739_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram6_run32 0 0 0 7 (103175474268170) true).map Grid.toRows)
private def box27739_12_gram6_right : Option (Grid 12) := box27739_12_gram6_rightRows.map Grid.ofRows
private theorem box27739_12_gram6_right_eq : splitChild? row27739Orientation.signs box27739_12_gram6_run32 0 0 0 7 (103175474268170) true = box27739_12_gram6_right := by decide +kernel

private def box27739_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram6_left.bind (run row27739Orientation.signs 19 0xb082b07282b1b2818270b170b7408130b720b296b0848073925353715271b621327021707310))).map Grid.toRows)
private def box27739_12_gram7_run0 : Option (Grid 12) := box27739_12_gram7_run0Rows.map Grid.ofRows
private theorem box27739_12_gram7_run0_eq : (box27739_12_gram6_left.bind (run row27739Orientation.signs 19 0xb082b07282b1b2818270b170b7408130b720b296b0848073925353715271b621327021707310)) = box27739_12_gram7_run0 := by decide +kernel

private theorem box27739_12_gram7_run : box27739_12_gram6_left.bind (run row27739Orientation.signs 19 0xb082b07282b1b2818270b170b7408130b720b296b0848073925353715271b621327021707310) = box27739_12_gram7_run0 :=
  box27739_12_gram7_run0_eq

def box27739_12_gram7 : Tree 12 := .close 19 0xb082b07282b1b2818270b170b7408130b720b296b0848073925353715271b621327021707310
private theorem box27739_12_gram7_checked : box27739_12_gram7.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27739_12_gram7_run (by decide +kernel)

private def box27739_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram6_right.bind (run row27739Orientation.signs 26 0xb082b07282b1b2818271b170b7408130b720b296b284b184b08480739253847153718271527180714071b6213270217095407310))).map Grid.toRows)
private def box27739_12_gram8_run0 : Option (Grid 12) := box27739_12_gram8_run0Rows.map Grid.ofRows
private theorem box27739_12_gram8_run0_eq : (box27739_12_gram6_right.bind (run row27739Orientation.signs 26 0xb082b07282b1b2818271b170b7408130b720b296b284b184b08480739253847153718271527180714071b6213270217095407310)) = box27739_12_gram8_run0 := by decide +kernel

private theorem box27739_12_gram8_run : box27739_12_gram6_right.bind (run row27739Orientation.signs 26 0xb082b07282b1b2818271b170b7408130b720b296b284b184b08480739253847153718271527180714071b6213270217095407310) = box27739_12_gram8_run0 :=
  box27739_12_gram8_run0_eq

def box27739_12_gram8 : Tree 12 := .close 26 0xb082b07282b1b2818271b170b7408130b720b296b284b184b08480739253847153718271527180714071b6213270217095407310
private theorem box27739_12_gram8_checked : box27739_12_gram8.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27739_12_gram8_run (by decide +kernel)

def box27739_12_gram6 : Tree 12 := .split 57 0xb296b284b1848193b6219840b296925390538471b18491749154b1938193984097409540619791749154905397409540b340905376219540531090536152b28182715271427150715341b290b1702170435095402130b6a4b0a4b084a0845074b08361738073425390534371407132707310 0 7 (103175474268170) box27739_12_gram7 box27739_12_gram8
private theorem box27739_12_gram6_checked : box27739_12_gram6.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box27739_12_gram6_run box27739_12_gram6_left_eq box27739_12_gram6_right_eq box27739_12_gram7_checked box27739_12_gram8_checked

private def box27739_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram5_right.bind (run row27739Orientation.signs 13 0xb1939153534143509130b3849753905353414350954090535071))).map Grid.toRows)
private def box27739_12_gram9_run0 : Option (Grid 12) := box27739_12_gram9_run0Rows.map Grid.ofRows
private theorem box27739_12_gram9_run0_eq : (box27739_12_gram5_right.bind (run row27739Orientation.signs 13 0xb1939153534143509130b3849753905353414350954090535071)) = box27739_12_gram9_run0 := by decide +kernel

private theorem box27739_12_gram9_run : box27739_12_gram5_right.bind (run row27739Orientation.signs 13 0xb1939153534143509130b3849753905353414350954090535071) = box27739_12_gram9_run0 :=
  box27739_12_gram9_run0_eq

private def box27739_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram9_run0 0 0 0 7 (119635425591505) false).map Grid.toRows)
private def box27739_12_gram9_left : Option (Grid 12) := box27739_12_gram9_leftRows.map Grid.ofRows
private theorem box27739_12_gram9_left_eq : splitChild? row27739Orientation.signs box27739_12_gram9_run0 0 0 0 7 (119635425591505) false = box27739_12_gram9_left := by decide +kernel

private def box27739_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram9_run0 0 0 0 7 (119635425591505) true).map Grid.toRows)
private def box27739_12_gram9_right : Option (Grid 12) := box27739_12_gram9_rightRows.map Grid.ofRows
private theorem box27739_12_gram9_right_eq : splitChild? row27739Orientation.signs box27739_12_gram9_run0 0 0 0 7 (119635425591505) true = box27739_12_gram9_right := by decide +kernel

private def box27739_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram9_left.bind (run row27739Orientation.signs 32 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b281857182715271427150715341b29021709740b5409540b296b695b0a4b384b184b084a0845074b5936493b08381732173807392534253647261727632537143714071427032707310))).map Grid.toRows)
private def box27739_12_gram10_run0 : Option (Grid 12) := box27739_12_gram10_run0Rows.map Grid.ofRows
private theorem box27739_12_gram10_run0_eq : (box27739_12_gram9_left.bind (run row27739Orientation.signs 32 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b281857182715271427150715341b29021709740b5409540b296b695b0a4b384b184b084a0845074b5936493b08381732173807392534253647261727632537143714071427032707310)) = box27739_12_gram10_run0 := by decide +kernel

private def box27739_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram10_run0.bind (run row27739Orientation.signs 29 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b2818571827152714271))).map Grid.toRows)
private def box27739_12_gram10_run32 : Option (Grid 12) := box27739_12_gram10_run32Rows.map Grid.ofRows
private theorem box27739_12_gram10_run32_eq : (box27739_12_gram10_run0.bind (run row27739Orientation.signs 29 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b2818571827152714271)) = box27739_12_gram10_run32 := by decide +kernel

private theorem box27739_12_gram10_run : box27739_12_gram9_left.bind (run row27739Orientation.signs 61 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b281857182715271427150715341b29021709740b5409540b296b695b0a4b384b184b084a0845074b5936493b08381732173807392534253647261727632537143714071427032707310) = box27739_12_gram10_run32 :=
  run_from_eq row27739Orientation.signs 32 29 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b281857182715271427150715341b29021709740b5409540b296b695b0a4b384b184b084a0845074b5936493b08381732173807392534253647261727632537143714071427032707310 box27739_12_gram10_run0_eq (box27739_12_gram10_run32_eq)

def box27739_12_gram10 : Tree 12 := .close 61 0x52b8b5a6b296b6a5b593b6839253b3526532534186214350954065ba86b96197b29698759174b59392539053b6426132b281857182715271427150715341b29021709740b5409540b296b695b0a4b384b184b084a0845074b5936493b08381732173807392534253647261727632537143714071427032707310
private theorem box27739_12_gram10_checked : box27739_12_gram10.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27739_12_gram10_run (by decide +kernel)

private def box27739_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram9_right.bind (run row27739Orientation.signs 26 0x65bab695b59395409053b781b79097409540b193b08391539053653253414031b384917486727632437180715071327097407310))).map Grid.toRows)
private def box27739_12_gram11_run0 : Option (Grid 12) := box27739_12_gram11_run0Rows.map Grid.ofRows
private theorem box27739_12_gram11_run0_eq : (box27739_12_gram9_right.bind (run row27739Orientation.signs 26 0x65bab695b59395409053b781b79097409540b193b08391539053653253414031b384917486727632437180715071327097407310)) = box27739_12_gram11_run0 := by decide +kernel

private theorem box27739_12_gram11_run : box27739_12_gram9_right.bind (run row27739Orientation.signs 26 0x65bab695b59395409053b781b79097409540b193b08391539053653253414031b384917486727632437180715071327097407310) = box27739_12_gram11_run0 :=
  box27739_12_gram11_run0_eq

private def box27739_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram11_run0 0 0 0 7 (123750413422339) false).map Grid.toRows)
private def box27739_12_gram11_left : Option (Grid 12) := box27739_12_gram11_leftRows.map Grid.ofRows
private theorem box27739_12_gram11_left_eq : splitChild? row27739Orientation.signs box27739_12_gram11_run0 0 0 0 7 (123750413422339) false = box27739_12_gram11_left := by decide +kernel

private def box27739_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27739Orientation.signs box27739_12_gram11_run0 0 0 0 7 (123750413422339) true).map Grid.toRows)
private def box27739_12_gram11_right : Option (Grid 12) := box27739_12_gram11_rightRows.map Grid.ofRows
private theorem box27739_12_gram11_right_eq : splitChild? row27739Orientation.signs box27739_12_gram11_run0 0 0 0 7 (123750413422339) true = box27739_12_gram11_right := by decide +kernel

private def box27739_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram11_left.bind (run row27739Orientation.signs 23 0x721021b8b296b176b6a5b6956175b593b19365738273817361732173925361539143763253714371327021707310))).map Grid.toRows)
private def box27739_12_gram12_run0 : Option (Grid 12) := box27739_12_gram12_run0Rows.map Grid.ofRows
private theorem box27739_12_gram12_run0_eq : (box27739_12_gram11_left.bind (run row27739Orientation.signs 23 0x721021b8b296b176b6a5b6956175b593b19365738273817361732173925361539143763253714371327021707310)) = box27739_12_gram12_run0 := by decide +kernel

private theorem box27739_12_gram12_run : box27739_12_gram11_left.bind (run row27739Orientation.signs 23 0x721021b8b296b176b6a5b6956175b593b19365738273817361732173925361539143763253714371327021707310) = box27739_12_gram12_run0 :=
  box27739_12_gram12_run0_eq

def box27739_12_gram12 : Tree 12 := .close 23 0x721021b8b296b176b6a5b6956175b593b19365738273817361732173925361539143763253714371327021707310
private theorem box27739_12_gram12_checked : box27739_12_gram12.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram11_left = true :=
  Tree.checkToFrom_close_eq box27739_12_gram12_run (by decide +kernel)

private def box27739_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram11_right.bind (run row27739Orientation.signs 24 0xb186b1768176b6a586a56175b593b19365328671534165bab6956175b384657352736173615391437632437132707310))).map Grid.toRows)
private def box27739_12_gram13_run0 : Option (Grid 12) := box27739_12_gram13_run0Rows.map Grid.ofRows
private theorem box27739_12_gram13_run0_eq : (box27739_12_gram11_right.bind (run row27739Orientation.signs 24 0xb186b1768176b6a586a56175b593b19365328671534165bab6956175b384657352736173615391437632437132707310)) = box27739_12_gram13_run0 := by decide +kernel

private theorem box27739_12_gram13_run : box27739_12_gram11_right.bind (run row27739Orientation.signs 24 0xb186b1768176b6a586a56175b593b19365328671534165bab6956175b384657352736173615391437632437132707310) = box27739_12_gram13_run0 :=
  box27739_12_gram13_run0_eq

def box27739_12_gram13 : Tree 12 := .close 24 0xb186b1768176b6a586a56175b593b19365328671534165bab6956175b384657352736173615391437632437132707310
private theorem box27739_12_gram13_checked : box27739_12_gram13.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27739_12_gram13_run (by decide +kernel)

def box27739_12_gram11 : Tree 12 := .split 26 0x65bab695b59395409053b781b79097409540b193b08391539053653253414031b384917486727632437180715071327097407310 0 7 (123750413422339) box27739_12_gram12 box27739_12_gram13
private theorem box27739_12_gram11_checked : box27739_12_gram11.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram9_right = true :=
  Tree.checkToFrom_split_eq box27739_12_gram11_run box27739_12_gram11_left_eq box27739_12_gram11_right_eq box27739_12_gram12_checked box27739_12_gram13_checked

def box27739_12_gram9 : Tree 12 := .split 13 0xb1939153534143509130b3849753905353414350954090535071 0 7 (119635425591505) box27739_12_gram10 box27739_12_gram11
private theorem box27739_12_gram9_checked : box27739_12_gram9.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box27739_12_gram9_run box27739_12_gram9_left_eq box27739_12_gram9_right_eq box27739_12_gram10_checked box27739_12_gram11_checked

def box27739_12_gram5 : Tree 12 := .split 0 0x0 0 7 (111405449929838) box27739_12_gram6 box27739_12_gram9
private theorem box27739_12_gram5_checked : box27739_12_gram5.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box27739_12_gram5_run box27739_12_gram5_left_eq box27739_12_gram5_right_eq box27739_12_gram6_checked box27739_12_gram9_checked

private def box27739_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27739_12_gram4_right.bind (run row27739Orientation.signs 31 0x53625341325065ba63b9b6a5b695b59365936573527376324371534150414031b590325095407310b384b084b08390535371437180715071407170317310))).map Grid.toRows)
private def box27739_12_gram14_run0 : Option (Grid 12) := box27739_12_gram14_run0Rows.map Grid.ofRows
private theorem box27739_12_gram14_run0_eq : (box27739_12_gram4_right.bind (run row27739Orientation.signs 31 0x53625341325065ba63b9b6a5b695b59365936573527376324371534150414031b590325095407310b384b084b08390535371437180715071407170317310)) = box27739_12_gram14_run0 := by decide +kernel

private theorem box27739_12_gram14_run : box27739_12_gram4_right.bind (run row27739Orientation.signs 31 0x53625341325065ba63b9b6a5b695b59365936573527376324371534150414031b590325095407310b384b084b08390535371437180715071407170317310) = box27739_12_gram14_run0 :=
  box27739_12_gram14_run0_eq

def box27739_12_gram14 : Tree 12 := .close 31 0x53625341325065ba63b9b6a5b695b59365936573527376324371534150414031b590325095407310b384b084b08390535371437180715071407170317310
private theorem box27739_12_gram14_checked : box27739_12_gram14.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27739_12_gram14_run (by decide +kernel)

def box27739_12_gram4 : Tree 12 := .split 7 0xb384705476534031435080715071 0 7 (127865401253173) box27739_12_gram5 box27739_12_gram14
private theorem box27739_12_gram4_checked : box27739_12_gram4.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27739_12_gram4_run box27739_12_gram4_left_eq box27739_12_gram4_right_eq box27739_12_gram5_checked box27739_12_gram14_checked

def box27739_12_gram0 : Tree 12 := .split 13 0x705450212150321050212150a8b4b184857184714371a0518541 0 7 (94945498606503) box27739_12_gram1 box27739_12_gram4
private theorem box27739_12_gram0_checked : box27739_12_gram0.checkToFrom row27739Orientation.signs (fun _ => false) box27739_12_start = true :=
  Tree.checkToFrom_split_eq box27739_12_gram0_run box27739_12_gram0_left_eq box27739_12_gram0_right_eq box27739_12_gram1_checked box27739_12_gram4_checked

def box27739_12 : CoherenceTree 12 := .box box27739_12_gram0

theorem box27739_12_checked : box27739_12.withAngles row27739Pattern row27739Orientation.signs row27739Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27739Pattern) (s := row27739Orientation.signs) (cuts := row27739Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27739_12_gram0)
    box27739_12_start_eq box27739_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
