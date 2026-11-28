module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_7_gram337_run : box36647_7_gram251_right.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram251_right :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram251_right

private def box36647_7_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram251_right 0 0 5 6 (172313925735362) false).map Grid.toRows)
private def box36647_7_gram337_left : Option (Grid 11) := box36647_7_gram337_leftRows.map Grid.ofRows
private theorem box36647_7_gram337_left_eq : splitChild? row36647Orientation.signs box36647_7_gram251_right 0 0 5 6 (172313925735362) false = box36647_7_gram337_left := by decide +kernel

private def box36647_7_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram251_right 0 0 5 6 (172313925735362) true).map Grid.toRows)
private def box36647_7_gram337_right : Option (Grid 11) := box36647_7_gram337_rightRows.map Grid.ofRows
private theorem box36647_7_gram337_right_eq : splitChild? row36647Orientation.signs box36647_7_gram251_right 0 0 5 6 (172313925735362) true = box36647_7_gram337_right := by decide +kernel

private def box36647_7_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram337_left.bind (run row36647Orientation.signs 3 0x42a621a5a265))).map Grid.toRows)
private def box36647_7_gram338_run0 : Option (Grid 11) := box36647_7_gram338_run0Rows.map Grid.ofRows
private theorem box36647_7_gram338_run0_eq : (box36647_7_gram337_left.bind (run row36647Orientation.signs 3 0x42a621a5a265)) = box36647_7_gram338_run0 := by decide +kernel

private theorem box36647_7_gram338_run : box36647_7_gram337_left.bind (run row36647Orientation.signs 3 0x42a621a5a265) = box36647_7_gram338_run0 :=
  box36647_7_gram338_run0_eq

private def box36647_7_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram338_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram338_left : Option (Grid 11) := box36647_7_gram338_leftRows.map Grid.ofRows
private theorem box36647_7_gram338_left_eq : splitChild? row36647Orientation.signs box36647_7_gram338_run0 0 0 4 5 (20257553397646) false = box36647_7_gram338_left := by decide +kernel

private def box36647_7_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram338_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram338_right : Option (Grid 11) := box36647_7_gram338_rightRows.map Grid.ofRows
private theorem box36647_7_gram338_right_eq : splitChild? row36647Orientation.signs box36647_7_gram338_run0 0 0 4 5 (20257553397646) true = box36647_7_gram338_right := by decide +kernel

private def box36647_7_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram338_left.bind (run row36647Orientation.signs 8 0x50626152605221546452a465426561949154425140515041))).map Grid.toRows)
private def box36647_7_gram339_run0 : Option (Grid 11) := box36647_7_gram339_run0Rows.map Grid.ofRows
private theorem box36647_7_gram339_run0_eq : (box36647_7_gram338_left.bind (run row36647Orientation.signs 8 0x50626152605221546452a465426561949154425140515041)) = box36647_7_gram339_run0 := by decide +kernel

private def box36647_7_gram339_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram339_run0.bind (run row36647Orientation.signs 4 0x5062615260522154))).map Grid.toRows)
private def box36647_7_gram339_run8 : Option (Grid 11) := box36647_7_gram339_run8Rows.map Grid.ofRows
private theorem box36647_7_gram339_run8_eq : (box36647_7_gram339_run0.bind (run row36647Orientation.signs 4 0x5062615260522154)) = box36647_7_gram339_run8 := by decide +kernel

private theorem box36647_7_gram339_run : box36647_7_gram338_left.bind (run row36647Orientation.signs 12 0x50626152605221546452a465426561949154425140515041) = box36647_7_gram339_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x50626152605221546452a465426561949154425140515041 box36647_7_gram339_run0_eq (box36647_7_gram339_run8_eq)

private def box36647_7_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram339_run8 0 0 4 6 (-126256981179818) false).map Grid.toRows)
private def box36647_7_gram339_left : Option (Grid 11) := box36647_7_gram339_leftRows.map Grid.ofRows
private theorem box36647_7_gram339_left_eq : splitChild? row36647Orientation.signs box36647_7_gram339_run8 0 0 4 6 (-126256981179818) false = box36647_7_gram339_left := by decide +kernel

private def box36647_7_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram339_run8 0 0 4 6 (-126256981179818) true).map Grid.toRows)
private def box36647_7_gram339_right : Option (Grid 11) := box36647_7_gram339_rightRows.map Grid.ofRows
private theorem box36647_7_gram339_right_eq : splitChild? row36647Orientation.signs box36647_7_gram339_run8 0 0 4 6 (-126256981179818) true = box36647_7_gram339_right := by decide +kernel

private def box36647_7_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram339_left.bind (run row36647Orientation.signs 8 0x61522165619491649154619498649564))).map Grid.toRows)
private def box36647_7_gram340_run0 : Option (Grid 11) := box36647_7_gram340_run0Rows.map Grid.ofRows
private theorem box36647_7_gram340_run0_eq : (box36647_7_gram339_left.bind (run row36647Orientation.signs 8 0x61522165619491649154619498649564)) = box36647_7_gram340_run0 := by decide +kernel

private theorem box36647_7_gram340_run : box36647_7_gram339_left.bind (run row36647Orientation.signs 8 0x61522165619491649154619498649564) = box36647_7_gram340_run0 :=
  box36647_7_gram340_run0_eq

private def box36647_7_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram340_run0 0 0 5 6 (159642561373885) false).map Grid.toRows)
private def box36647_7_gram340_left : Option (Grid 11) := box36647_7_gram340_leftRows.map Grid.ofRows
private theorem box36647_7_gram340_left_eq : splitChild? row36647Orientation.signs box36647_7_gram340_run0 0 0 5 6 (159642561373885) false = box36647_7_gram340_left := by decide +kernel

private def box36647_7_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram340_run0 0 0 5 6 (159642561373885) true).map Grid.toRows)
private def box36647_7_gram340_right : Option (Grid 11) := box36647_7_gram340_rightRows.map Grid.ofRows
private theorem box36647_7_gram340_right_eq : splitChild? row36647Orientation.signs box36647_7_gram340_run0 0 0 5 6 (159642561373885) true = box36647_7_gram340_right := by decide +kernel

private def box36647_7_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram340_left.bind (run row36647Orientation.signs 8 0x60a5a08450626052506140616041809686a490546152605240525042506140519041a4654265216595646152))).map Grid.toRows)
private def box36647_7_gram341_run0 : Option (Grid 11) := box36647_7_gram341_run0Rows.map Grid.ofRows
private theorem box36647_7_gram341_run0_eq : (box36647_7_gram340_left.bind (run row36647Orientation.signs 8 0x60a5a08450626052506140616041809686a490546152605240525042506140519041a4654265216595646152)) = box36647_7_gram341_run0 := by decide +kernel

private def box36647_7_gram341_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram341_run0.bind (run row36647Orientation.signs 8 0x60a5a08450626052506140616041809686a490546152605240525042))).map Grid.toRows)
private def box36647_7_gram341_run8 : Option (Grid 11) := box36647_7_gram341_run8Rows.map Grid.ofRows
private theorem box36647_7_gram341_run8_eq : (box36647_7_gram341_run0.bind (run row36647Orientation.signs 8 0x60a5a08450626052506140616041809686a490546152605240525042)) = box36647_7_gram341_run8 := by decide +kernel

private def box36647_7_gram341_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram341_run8.bind (run row36647Orientation.signs 6 0x60a5a0845062605250614061))).map Grid.toRows)
private def box36647_7_gram341_run16 : Option (Grid 11) := box36647_7_gram341_run16Rows.map Grid.ofRows
private theorem box36647_7_gram341_run16_eq : (box36647_7_gram341_run8.bind (run row36647Orientation.signs 6 0x60a5a0845062605250614061)) = box36647_7_gram341_run16 := by decide +kernel

private theorem box36647_7_gram341_run : box36647_7_gram340_left.bind (run row36647Orientation.signs 22 0x60a5a08450626052506140616041809686a490546152605240525042506140519041a4654265216595646152) = box36647_7_gram341_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x60a5a08450626052506140616041809686a490546152605240525042506140519041a4654265216595646152 box36647_7_gram341_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x60a5a08450626052506140616041809686a490546152605240525042 box36647_7_gram341_run8_eq (box36647_7_gram341_run16_eq))

def box36647_7_gram341 : Tree 11 := .close 22 0x60a5a08450626052506140616041809686a490546152605240525042506140519041a4654265216595646152
private theorem box36647_7_gram341_checked : box36647_7_gram341.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram340_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram341_run (by decide +kernel)

private def box36647_7_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram340_right.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041a465a265426521654065956460525061))).map Grid.toRows)
private def box36647_7_gram342_run0 : Option (Grid 11) := box36647_7_gram342_run0Rows.map Grid.ofRows
private theorem box36647_7_gram342_run0_eq : (box36647_7_gram340_right.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041a465a265426521654065956460525061)) = box36647_7_gram342_run0 := by decide +kernel

private def box36647_7_gram342_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram342_run0.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041))).map Grid.toRows)
private def box36647_7_gram342_run8 : Option (Grid 11) := box36647_7_gram342_run8Rows.map Grid.ofRows
private theorem box36647_7_gram342_run8_eq : (box36647_7_gram342_run0.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041)) = box36647_7_gram342_run8 := by decide +kernel

private def box36647_7_gram342_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram342_run8.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4))).map Grid.toRows)
private def box36647_7_gram342_run16 : Option (Grid 11) := box36647_7_gram342_run16Rows.map Grid.ofRows
private theorem box36647_7_gram342_run16_eq : (box36647_7_gram342_run8.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4)) = box36647_7_gram342_run16 := by decide +kernel

private def box36647_7_gram342_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram342_run16.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052))).map Grid.toRows)
private def box36647_7_gram342_run24 : Option (Grid 11) := box36647_7_gram342_run24Rows.map Grid.ofRows
private theorem box36647_7_gram342_run24_eq : (box36647_7_gram342_run16.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052)) = box36647_7_gram342_run24 := by decide +kernel

private def box36647_7_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram342_run24.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041))).map Grid.toRows)
private def box36647_7_gram342_run32 : Option (Grid 11) := box36647_7_gram342_run32Rows.map Grid.ofRows
private theorem box36647_7_gram342_run32_eq : (box36647_7_gram342_run24.bind (run row36647Orientation.signs 8 0xa210a098809686a4a084a964986490546452605250425061406190416041)) = box36647_7_gram342_run32 := by decide +kernel

private def box36647_7_gram342_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram342_run32.bind (run row36647Orientation.signs 7 0xa210a098809686a4a084a9649864))).map Grid.toRows)
private def box36647_7_gram342_run40 : Option (Grid 11) := box36647_7_gram342_run40Rows.map Grid.ofRows
private theorem box36647_7_gram342_run40_eq : (box36647_7_gram342_run32.bind (run row36647Orientation.signs 7 0xa210a098809686a4a084a9649864)) = box36647_7_gram342_run40 := by decide +kernel

private theorem box36647_7_gram342_run : box36647_7_gram340_right.bind (run row36647Orientation.signs 47 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041a465a265426521654065956460525061) = box36647_7_gram342_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041a465a265426521654065956460525061 box36647_7_gram342_run0_eq (run_from_eq row36647Orientation.signs 8 31 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041 box36647_7_gram342_run8_eq (run_from_eq row36647Orientation.signs 8 23 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4 box36647_7_gram342_run16_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052 box36647_7_gram342_run24_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a098809686a4a084a964986490546452605250425061406190416041 box36647_7_gram342_run32_eq (box36647_7_gram342_run40_eq)))))

def box36647_7_gram342 : Tree 11 := .close 47 0xa210a098809686a4a084a964986490546452605250425061406190416041421040a88096a065a084986490546052504250619051405142108096406586a4916490546152a0526052504290519041a465a265426521654065956460525061
private theorem box36647_7_gram342_checked : box36647_7_gram342.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram340_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram342_run (by decide +kernel)

def box36647_7_gram340 : Tree 11 := .split 8 0x61522165619491649154619498649564 5 6 (159642561373885) box36647_7_gram341 box36647_7_gram342
private theorem box36647_7_gram340_checked : box36647_7_gram340.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram339_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram340_run box36647_7_gram340_left_eq box36647_7_gram340_right_eq box36647_7_gram341_checked box36647_7_gram342_checked

private def box36647_7_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram339_right.bind (run row36647Orientation.signs 8 0x9086986490545062645260524052504286a1506160414065816460546152605250424265216586a48194619495649164))).map Grid.toRows)
private def box36647_7_gram343_run0 : Option (Grid 11) := box36647_7_gram343_run0Rows.map Grid.ofRows
private theorem box36647_7_gram343_run0_eq : (box36647_7_gram339_right.bind (run row36647Orientation.signs 8 0x9086986490545062645260524052504286a1506160414065816460546152605250424265216586a48194619495649164)) = box36647_7_gram343_run0 := by decide +kernel

private def box36647_7_gram343_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram343_run0.bind (run row36647Orientation.signs 8 0x9086986490545062645260524052504286a15061604140658164605461526052))).map Grid.toRows)
private def box36647_7_gram343_run8 : Option (Grid 11) := box36647_7_gram343_run8Rows.map Grid.ofRows
private theorem box36647_7_gram343_run8_eq : (box36647_7_gram343_run0.bind (run row36647Orientation.signs 8 0x9086986490545062645260524052504286a15061604140658164605461526052)) = box36647_7_gram343_run8 := by decide +kernel

private def box36647_7_gram343_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram343_run8.bind (run row36647Orientation.signs 8 0x90869864905450626452605240525042))).map Grid.toRows)
private def box36647_7_gram343_run16 : Option (Grid 11) := box36647_7_gram343_run16Rows.map Grid.ofRows
private theorem box36647_7_gram343_run16_eq : (box36647_7_gram343_run8.bind (run row36647Orientation.signs 8 0x90869864905450626452605240525042)) = box36647_7_gram343_run16 := by decide +kernel

private theorem box36647_7_gram343_run : box36647_7_gram339_right.bind (run row36647Orientation.signs 24 0x9086986490545062645260524052504286a1506160414065816460546152605250424265216586a48194619495649164) = box36647_7_gram343_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x9086986490545062645260524052504286a1506160414065816460546152605250424265216586a48194619495649164 box36647_7_gram343_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x9086986490545062645260524052504286a15061604140658164605461526052 box36647_7_gram343_run8_eq (box36647_7_gram343_run16_eq))

def box36647_7_gram343 : Tree 11 := .close 24 0x9086986490545062645260524052504286a1506160414065816460546152605250424265216586a48194619495649164
private theorem box36647_7_gram343_checked : box36647_7_gram343.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram339_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram343_run (by decide +kernel)

def box36647_7_gram339 : Tree 11 := .split 12 0x50626152605221546452a465426561949154425140515041 4 6 (-126256981179818) box36647_7_gram340 box36647_7_gram343
private theorem box36647_7_gram339_checked : box36647_7_gram339.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram338_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram339_run box36647_7_gram339_left_eq box36647_7_gram339_right_eq box36647_7_gram340_checked box36647_7_gram343_checked

private def box36647_7_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram338_right.bind (run row36647Orientation.signs 6 0x52646452654242a6a4654251))).map Grid.toRows)
private def box36647_7_gram344_run0 : Option (Grid 11) := box36647_7_gram344_run0Rows.map Grid.ofRows
private theorem box36647_7_gram344_run0_eq : (box36647_7_gram338_right.bind (run row36647Orientation.signs 6 0x52646452654242a6a4654251)) = box36647_7_gram344_run0 := by decide +kernel

private theorem box36647_7_gram344_run : box36647_7_gram338_right.bind (run row36647Orientation.signs 6 0x52646452654242a6a4654251) = box36647_7_gram344_run0 :=
  box36647_7_gram344_run0_eq

def box36647_7_gram344 : Tree 11 := .close 6 0x52646452654242a6a4654251
private theorem box36647_7_gram344_checked : box36647_7_gram344.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram338_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram344_run (by decide +kernel)

def box36647_7_gram338 : Tree 11 := .split 3 0x42a621a5a265 4 5 (20257553397646) box36647_7_gram339 box36647_7_gram344
private theorem box36647_7_gram338_checked : box36647_7_gram338.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram337_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram338_run box36647_7_gram338_left_eq box36647_7_gram338_right_eq box36647_7_gram339_checked box36647_7_gram344_checked

private def box36647_7_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram337_right.bind (run row36647Orientation.signs 6 0x429676a5a752615221a5a265))).map Grid.toRows)
private def box36647_7_gram345_run0 : Option (Grid 11) := box36647_7_gram345_run0Rows.map Grid.ofRows
private theorem box36647_7_gram345_run0_eq : (box36647_7_gram337_right.bind (run row36647Orientation.signs 6 0x429676a5a752615221a5a265)) = box36647_7_gram345_run0 := by decide +kernel

private theorem box36647_7_gram345_run : box36647_7_gram337_right.bind (run row36647Orientation.signs 6 0x429676a5a752615221a5a265) = box36647_7_gram345_run0 :=
  box36647_7_gram345_run0_eq

private def box36647_7_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram345_run0 0 0 4 5 (20257553397646) false).map Grid.toRows)
private def box36647_7_gram345_left : Option (Grid 11) := box36647_7_gram345_leftRows.map Grid.ofRows
private theorem box36647_7_gram345_left_eq : splitChild? row36647Orientation.signs box36647_7_gram345_run0 0 0 4 5 (20257553397646) false = box36647_7_gram345_left := by decide +kernel

private def box36647_7_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram345_run0 0 0 4 5 (20257553397646) true).map Grid.toRows)
private def box36647_7_gram345_right : Option (Grid 11) := box36647_7_gram345_rightRows.map Grid.ofRows
private theorem box36647_7_gram345_right_eq : splitChild? row36647Orientation.signs box36647_7_gram345_run0 0 0 4 5 (20257553397646) true = box36647_7_gram345_right := by decide +kernel

private def box36647_7_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram345_left.bind (run row36647Orientation.signs 8 0x40519041915450626052425140515041))).map Grid.toRows)
private def box36647_7_gram346_run0 : Option (Grid 11) := box36647_7_gram346_run0Rows.map Grid.ofRows
private theorem box36647_7_gram346_run0_eq : (box36647_7_gram345_left.bind (run row36647Orientation.signs 8 0x40519041915450626052425140515041)) = box36647_7_gram346_run0 := by decide +kernel

private theorem box36647_7_gram346_run : box36647_7_gram345_left.bind (run row36647Orientation.signs 8 0x40519041915450626052425140515041) = box36647_7_gram346_run0 :=
  box36647_7_gram346_run0_eq

private def box36647_7_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram346_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram346_left : Option (Grid 11) := box36647_7_gram346_leftRows.map Grid.ofRows
private theorem box36647_7_gram346_left_eq : splitChild? row36647Orientation.signs box36647_7_gram346_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram346_left := by decide +kernel

private def box36647_7_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram346_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram346_right : Option (Grid 11) := box36647_7_gram346_rightRows.map Grid.ofRows
private theorem box36647_7_gram346_right_eq : splitChild? row36647Orientation.signs box36647_7_gram346_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram346_right := by decide +kernel

private theorem box36647_7_gram347_run : box36647_7_gram346_left.bind (run row36647Orientation.signs 0 0x0) = box36647_7_gram346_left :=
  run_from_zero row36647Orientation.signs 0 box36647_7_gram346_left

private def box36647_7_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram346_left 0 0 5 6 (184985290096838) false).map Grid.toRows)
private def box36647_7_gram347_left : Option (Grid 11) := box36647_7_gram347_leftRows.map Grid.ofRows
private theorem box36647_7_gram347_left_eq : splitChild? row36647Orientation.signs box36647_7_gram346_left 0 0 5 6 (184985290096838) false = box36647_7_gram347_left := by decide +kernel

private def box36647_7_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram346_left 0 0 5 6 (184985290096838) true).map Grid.toRows)
private def box36647_7_gram347_right : Option (Grid 11) := box36647_7_gram347_rightRows.map Grid.ofRows
private theorem box36647_7_gram347_right_eq : splitChild? row36647Orientation.signs box36647_7_gram346_left 0 0 5 6 (184985290096838) true = box36647_7_gram347_right := by decide +kernel

private def box36647_7_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram347_left.bind (run row36647Orientation.signs 4 0x986486a4a4654265))).map Grid.toRows)
private def box36647_7_gram348_run0 : Option (Grid 11) := box36647_7_gram348_run0Rows.map Grid.ofRows
private theorem box36647_7_gram348_run0_eq : (box36647_7_gram347_left.bind (run row36647Orientation.signs 4 0x986486a4a4654265)) = box36647_7_gram348_run0 := by decide +kernel

private theorem box36647_7_gram348_run : box36647_7_gram347_left.bind (run row36647Orientation.signs 4 0x986486a4a4654265) = box36647_7_gram348_run0 :=
  box36647_7_gram348_run0_eq

private def box36647_7_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram348_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram348_left : Option (Grid 11) := box36647_7_gram348_leftRows.map Grid.ofRows
private theorem box36647_7_gram348_left_eq : splitChild? row36647Orientation.signs box36647_7_gram348_run0 0 0 4 5 (7586189036170) false = box36647_7_gram348_left := by decide +kernel

private def box36647_7_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram348_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram348_right : Option (Grid 11) := box36647_7_gram348_rightRows.map Grid.ofRows
private theorem box36647_7_gram348_right_eq : splitChild? row36647Orientation.signs box36647_7_gram348_run0 0 0 4 5 (7586189036170) true = box36647_7_gram348_right := by decide +kernel

private def box36647_7_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram348_left.bind (run row36647Orientation.signs 8 0xa098809660a5a06586a4a084a9649864905460546452a0524052504242108096426595642154905460524052504242515041))).map Grid.toRows)
private def box36647_7_gram349_run0 : Option (Grid 11) := box36647_7_gram349_run0Rows.map Grid.ofRows
private theorem box36647_7_gram349_run0_eq : (box36647_7_gram348_left.bind (run row36647Orientation.signs 8 0xa098809660a5a06586a4a084a9649864905460546452a0524052504242108096426595642154905460524052504242515041)) = box36647_7_gram349_run0 := by decide +kernel

private def box36647_7_gram349_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram349_run0.bind (run row36647Orientation.signs 8 0xa098809660a5a06586a4a084a9649864905460546452a05240525042421080964265))).map Grid.toRows)
private def box36647_7_gram349_run8 : Option (Grid 11) := box36647_7_gram349_run8Rows.map Grid.ofRows
private theorem box36647_7_gram349_run8_eq : (box36647_7_gram349_run0.bind (run row36647Orientation.signs 8 0xa098809660a5a06586a4a084a9649864905460546452a05240525042421080964265)) = box36647_7_gram349_run8 := by decide +kernel

private def box36647_7_gram349_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram349_run8.bind (run row36647Orientation.signs 8 0xa098809660a5a06586a4a084a96498649054))).map Grid.toRows)
private def box36647_7_gram349_run16 : Option (Grid 11) := box36647_7_gram349_run16Rows.map Grid.ofRows
private theorem box36647_7_gram349_run16_eq : (box36647_7_gram349_run8.bind (run row36647Orientation.signs 8 0xa098809660a5a06586a4a084a96498649054)) = box36647_7_gram349_run16 := by decide +kernel

private def box36647_7_gram349_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram349_run16.bind (run row36647Orientation.signs 1 0xa098))).map Grid.toRows)
private def box36647_7_gram349_run24 : Option (Grid 11) := box36647_7_gram349_run24Rows.map Grid.ofRows
private theorem box36647_7_gram349_run24_eq : (box36647_7_gram349_run16.bind (run row36647Orientation.signs 1 0xa098)) = box36647_7_gram349_run24 := by decide +kernel

private theorem box36647_7_gram349_run : box36647_7_gram348_left.bind (run row36647Orientation.signs 25 0xa098809660a5a06586a4a084a9649864905460546452a0524052504242108096426595642154905460524052504242515041) = box36647_7_gram349_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa098809660a5a06586a4a084a9649864905460546452a0524052504242108096426595642154905460524052504242515041 box36647_7_gram349_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa098809660a5a06586a4a084a9649864905460546452a05240525042421080964265 box36647_7_gram349_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa098809660a5a06586a4a084a96498649054 box36647_7_gram349_run16_eq (box36647_7_gram349_run24_eq)))

def box36647_7_gram349 : Tree 11 := .close 25 0xa098809660a5a06586a4a084a9649864905460546452a0524052504242108096426595642154905460524052504242515041
private theorem box36647_7_gram349_checked : box36647_7_gram349.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram348_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram349_run (by decide +kernel)

private def box36647_7_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram348_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_7_gram350_run0 : Option (Grid 11) := box36647_7_gram350_run0Rows.map Grid.ofRows
private theorem box36647_7_gram350_run0_eq : (box36647_7_gram348_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_7_gram350_run0 := by decide +kernel

private theorem box36647_7_gram350_run : box36647_7_gram348_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_7_gram350_run0 :=
  box36647_7_gram350_run0_eq

def box36647_7_gram350 : Tree 11 := .close 2 0x65424251
private theorem box36647_7_gram350_checked : box36647_7_gram350.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram348_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram350_run (by decide +kernel)

def box36647_7_gram348 : Tree 11 := .split 4 0x986486a4a4654265 4 5 (7586189036170) box36647_7_gram349 box36647_7_gram350
private theorem box36647_7_gram348_checked : box36647_7_gram348.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram347_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram348_run box36647_7_gram348_left_eq box36647_7_gram348_right_eq box36647_7_gram349_checked box36647_7_gram350_checked

private def box36647_7_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram347_right.bind (run row36647Orientation.signs 7 0x986486a421a5a465a26542659564))).map Grid.toRows)
private def box36647_7_gram351_run0 : Option (Grid 11) := box36647_7_gram351_run0Rows.map Grid.ofRows
private theorem box36647_7_gram351_run0_eq : (box36647_7_gram347_right.bind (run row36647Orientation.signs 7 0x986486a421a5a465a26542659564)) = box36647_7_gram351_run0 := by decide +kernel

private theorem box36647_7_gram351_run : box36647_7_gram347_right.bind (run row36647Orientation.signs 7 0x986486a421a5a465a26542659564) = box36647_7_gram351_run0 :=
  box36647_7_gram351_run0_eq

private def box36647_7_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram351_run0 0 0 4 5 (7586189036170) false).map Grid.toRows)
private def box36647_7_gram351_left : Option (Grid 11) := box36647_7_gram351_leftRows.map Grid.ofRows
private theorem box36647_7_gram351_left_eq : splitChild? row36647Orientation.signs box36647_7_gram351_run0 0 0 4 5 (7586189036170) false = box36647_7_gram351_left := by decide +kernel

private def box36647_7_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram351_run0 0 0 4 5 (7586189036170) true).map Grid.toRows)
private def box36647_7_gram351_right : Option (Grid 11) := box36647_7_gram351_rightRows.map Grid.ofRows
private theorem box36647_7_gram351_right_eq : splitChild? row36647Orientation.signs box36647_7_gram351_run0 0 0 4 5 (7586189036170) true = box36647_7_gram351_right := by decide +kernel

private def box36647_7_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram351_left.bind (run row36647Orientation.signs 8 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465426595649054a0526052405242515041))).map Grid.toRows)
private def box36647_7_gram352_run0 : Option (Grid 11) := box36647_7_gram352_run0Rows.map Grid.ofRows
private theorem box36647_7_gram352_run0_eq : (box36647_7_gram351_left.bind (run row36647Orientation.signs 8 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465426595649054a0526052405242515041)) = box36647_7_gram352_run0 := by decide +kernel

private def box36647_7_gram352_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram352_run0.bind (run row36647Orientation.signs 8 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465))).map Grid.toRows)
private def box36647_7_gram352_run8 : Option (Grid 11) := box36647_7_gram352_run8Rows.map Grid.ofRows
private theorem box36647_7_gram352_run8_eq : (box36647_7_gram352_run0.bind (run row36647Orientation.signs 8 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465)) = box36647_7_gram352_run8 := by decide +kernel

private def box36647_7_gram352_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram352_run8.bind (run row36647Orientation.signs 8 0xa381a32181603240814031402140431040a88096a06586a46194a08498649154))).map Grid.toRows)
private def box36647_7_gram352_run16 : Option (Grid 11) := box36647_7_gram352_run16Rows.map Grid.ofRows
private theorem box36647_7_gram352_run16_eq : (box36647_7_gram352_run8.bind (run row36647Orientation.signs 8 0xa381a32181603240814031402140431040a88096a06586a46194a08498649154)) = box36647_7_gram352_run16 := by decide +kernel

private def box36647_7_gram352_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram352_run16.bind (run row36647Orientation.signs 8 0xa381a321816032408140314021404310))).map Grid.toRows)
private def box36647_7_gram352_run24 : Option (Grid 11) := box36647_7_gram352_run24Rows.map Grid.ofRows
private theorem box36647_7_gram352_run24_eq : (box36647_7_gram352_run16.bind (run row36647Orientation.signs 8 0xa381a321816032408140314021404310)) = box36647_7_gram352_run24 := by decide +kernel

private theorem box36647_7_gram352_run : box36647_7_gram351_left.bind (run row36647Orientation.signs 32 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465426595649054a0526052405242515041) = box36647_7_gram352_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465426595649054a0526052405242515041 box36647_7_gram352_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465 box36647_7_gram352_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa381a32181603240814031402140431040a88096a06586a46194a08498649154 box36647_7_gram352_run16_eq (box36647_7_gram352_run24_eq)))

def box36647_7_gram352 : Tree 11 := .close 32 0xa381a32181603240814031402140431040a88096a06586a46194a084986491549054645260524052504242108096a465426595649054a0526052405242515041
private theorem box36647_7_gram352_checked : box36647_7_gram352.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram351_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram352_run (by decide +kernel)

private def box36647_7_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram351_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_7_gram353_run0 : Option (Grid 11) := box36647_7_gram353_run0Rows.map Grid.ofRows
private theorem box36647_7_gram353_run0_eq : (box36647_7_gram351_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_7_gram353_run0 := by decide +kernel

private theorem box36647_7_gram353_run : box36647_7_gram351_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_7_gram353_run0 :=
  box36647_7_gram353_run0_eq

def box36647_7_gram353 : Tree 11 := .close 2 0x65424251
private theorem box36647_7_gram353_checked : box36647_7_gram353.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram351_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram353_run (by decide +kernel)

def box36647_7_gram351 : Tree 11 := .split 7 0x986486a421a5a465a26542659564 4 5 (7586189036170) box36647_7_gram352 box36647_7_gram353
private theorem box36647_7_gram351_checked : box36647_7_gram351.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram347_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram351_run box36647_7_gram351_left_eq box36647_7_gram351_right_eq box36647_7_gram352_checked box36647_7_gram353_checked

def box36647_7_gram347 : Tree 11 := .split 0 0x0 5 6 (184985290096838) box36647_7_gram348 box36647_7_gram351
private theorem box36647_7_gram347_checked : box36647_7_gram347.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram346_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram347_run box36647_7_gram347_left_eq box36647_7_gram347_right_eq box36647_7_gram348_checked box36647_7_gram351_checked

private def box36647_7_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram346_right.bind (run row36647Orientation.signs 6 0x654242104051215050424265))).map Grid.toRows)
private def box36647_7_gram354_run0 : Option (Grid 11) := box36647_7_gram354_run0Rows.map Grid.ofRows
private theorem box36647_7_gram354_run0_eq : (box36647_7_gram346_right.bind (run row36647Orientation.signs 6 0x654242104051215050424265)) = box36647_7_gram354_run0 := by decide +kernel

private theorem box36647_7_gram354_run : box36647_7_gram346_right.bind (run row36647Orientation.signs 6 0x654242104051215050424265) = box36647_7_gram354_run0 :=
  box36647_7_gram354_run0_eq

def box36647_7_gram354 : Tree 11 := .close 6 0x654242104051215050424265
private theorem box36647_7_gram354_checked : box36647_7_gram354.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram346_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram354_run (by decide +kernel)

def box36647_7_gram346 : Tree 11 := .split 8 0x40519041915450626052425140515041 4 6 (-121628468289458) box36647_7_gram347 box36647_7_gram354
private theorem box36647_7_gram346_checked : box36647_7_gram346.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram345_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram346_run box36647_7_gram346_left_eq box36647_7_gram346_right_eq box36647_7_gram347_checked box36647_7_gram354_checked

private def box36647_7_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram345_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_7_gram355_run0 : Option (Grid 11) := box36647_7_gram355_run0Rows.map Grid.ofRows
private theorem box36647_7_gram355_run0_eq : (box36647_7_gram345_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_7_gram355_run0 := by decide +kernel

private theorem box36647_7_gram355_run : box36647_7_gram345_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_7_gram355_run0 :=
  box36647_7_gram355_run0_eq

private def box36647_7_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram355_run0 0 0 4 6 (-121628468289458) false).map Grid.toRows)
private def box36647_7_gram355_left : Option (Grid 11) := box36647_7_gram355_leftRows.map Grid.ofRows
private theorem box36647_7_gram355_left_eq : splitChild? row36647Orientation.signs box36647_7_gram355_run0 0 0 4 6 (-121628468289458) false = box36647_7_gram355_left := by decide +kernel

private def box36647_7_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram355_run0 0 0 4 6 (-121628468289458) true).map Grid.toRows)
private def box36647_7_gram355_right : Option (Grid 11) := box36647_7_gram355_rightRows.map Grid.ofRows
private theorem box36647_7_gram355_right_eq : splitChild? row36647Orientation.signs box36647_7_gram355_run0 0 0 4 6 (-121628468289458) true = box36647_7_gram355_right := by decide +kernel

private def box36647_7_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram355_left.bind (run row36647Orientation.signs 8 0x526464526542425142969276217676949254746242514297217661949154746274959564))).map Grid.toRows)
private def box36647_7_gram356_run0 : Option (Grid 11) := box36647_7_gram356_run0Rows.map Grid.ofRows
private theorem box36647_7_gram356_run0_eq : (box36647_7_gram355_left.bind (run row36647Orientation.signs 8 0x526464526542425142969276217676949254746242514297217661949154746274959564)) = box36647_7_gram356_run0 := by decide +kernel

private def box36647_7_gram356_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram356_run0.bind (run row36647Orientation.signs 8 0x5264645265424251429692762176769492547462))).map Grid.toRows)
private def box36647_7_gram356_run8 : Option (Grid 11) := box36647_7_gram356_run8Rows.map Grid.ofRows
private theorem box36647_7_gram356_run8_eq : (box36647_7_gram356_run0.bind (run row36647Orientation.signs 8 0x5264645265424251429692762176769492547462)) = box36647_7_gram356_run8 := by decide +kernel

private def box36647_7_gram356_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram356_run8.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_7_gram356_run16 : Option (Grid 11) := box36647_7_gram356_run16Rows.map Grid.ofRows
private theorem box36647_7_gram356_run16_eq : (box36647_7_gram356_run8.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_7_gram356_run16 := by decide +kernel

private theorem box36647_7_gram356_run : box36647_7_gram355_left.bind (run row36647Orientation.signs 18 0x526464526542425142969276217676949254746242514297217661949154746274959564) = box36647_7_gram356_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x526464526542425142969276217676949254746242514297217661949154746274959564 box36647_7_gram356_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5264645265424251429692762176769492547462 box36647_7_gram356_run8_eq (box36647_7_gram356_run16_eq))

def box36647_7_gram356 : Tree 11 := .close 18 0x526464526542425142969276217676949254746242514297217661949154746274959564
private theorem box36647_7_gram356_checked : box36647_7_gram356.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram355_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram356_run (by decide +kernel)

private def box36647_7_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram355_right.bind (run row36647Orientation.signs 6 0x654242767495769495647462))).map Grid.toRows)
private def box36647_7_gram357_run0 : Option (Grid 11) := box36647_7_gram357_run0Rows.map Grid.ofRows
private theorem box36647_7_gram357_run0_eq : (box36647_7_gram355_right.bind (run row36647Orientation.signs 6 0x654242767495769495647462)) = box36647_7_gram357_run0 := by decide +kernel

private theorem box36647_7_gram357_run : box36647_7_gram355_right.bind (run row36647Orientation.signs 6 0x654242767495769495647462) = box36647_7_gram357_run0 :=
  box36647_7_gram357_run0_eq

def box36647_7_gram357 : Tree 11 := .close 6 0x654242767495769495647462
private theorem box36647_7_gram357_checked : box36647_7_gram357.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram355_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram357_run (by decide +kernel)

def box36647_7_gram355 : Tree 11 := .split 1 0x4251 4 6 (-121628468289458) box36647_7_gram356 box36647_7_gram357
private theorem box36647_7_gram355_checked : box36647_7_gram355.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram345_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram355_run box36647_7_gram355_left_eq box36647_7_gram355_right_eq box36647_7_gram356_checked box36647_7_gram357_checked

def box36647_7_gram345 : Tree 11 := .split 6 0x429676a5a752615221a5a265 4 5 (20257553397646) box36647_7_gram346 box36647_7_gram355
private theorem box36647_7_gram345_checked : box36647_7_gram345.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram337_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram345_run box36647_7_gram345_left_eq box36647_7_gram345_right_eq box36647_7_gram346_checked box36647_7_gram355_checked

def box36647_7_gram337 : Tree 11 := .split 0 0x0 5 6 (172313925735362) box36647_7_gram338 box36647_7_gram345
theorem box36647_7_gram337_checked : box36647_7_gram337.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram251_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram337_run box36647_7_gram337_left_eq box36647_7_gram337_right_eq box36647_7_gram338_checked box36647_7_gram345_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
