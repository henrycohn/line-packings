module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram168_right.bind (run row36647Orientation.signs 6 0x86a45021a465a26521656152))).map Grid.toRows)
private def box36647_15_gram182_run0 : Option (Grid 11) := box36647_15_gram182_run0Rows.map Grid.ofRows
private theorem box36647_15_gram182_run0_eq : (box36647_15_gram168_right.bind (run row36647Orientation.signs 6 0x86a45021a465a26521656152)) = box36647_15_gram182_run0 := by decide +kernel

private theorem box36647_15_gram182_run : box36647_15_gram168_right.bind (run row36647Orientation.signs 6 0x86a45021a465a26521656152) = box36647_15_gram182_run0 :=
  box36647_15_gram182_run0_eq

private def box36647_15_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram182_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram182_left : Option (Grid 11) := box36647_15_gram182_leftRows.map Grid.ofRows
private theorem box36647_15_gram182_left_eq : splitChild? row36647Orientation.signs box36647_15_gram182_run0 0 0 4 5 (16915968338578) false = box36647_15_gram182_left := by decide +kernel

private def box36647_15_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram182_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram182_right : Option (Grid 11) := box36647_15_gram182_rightRows.map Grid.ofRows
private theorem box36647_15_gram182_right_eq : splitChild? row36647Orientation.signs box36647_15_gram182_run0 0 0 4 5 (16915968338578) true = box36647_15_gram182_right := by decide +kernel

private def box36647_15_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram182_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041))).map Grid.toRows)
private def box36647_15_gram183_run0 : Option (Grid 11) := box36647_15_gram183_run0Rows.map Grid.ofRows
private theorem box36647_15_gram183_run0_eq : (box36647_15_gram182_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041)) = box36647_15_gram183_run0 := by decide +kernel

private theorem box36647_15_gram183_run : box36647_15_gram182_left.bind (run row36647Orientation.signs 5 0x86a4a465605240515041) = box36647_15_gram183_run0 :=
  box36647_15_gram183_run0_eq

private def box36647_15_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram183_run0 0 0 4 6 (-139702372770378) false).map Grid.toRows)
private def box36647_15_gram183_left : Option (Grid 11) := box36647_15_gram183_leftRows.map Grid.ofRows
private theorem box36647_15_gram183_left_eq : splitChild? row36647Orientation.signs box36647_15_gram183_run0 0 0 4 6 (-139702372770378) false = box36647_15_gram183_left := by decide +kernel

private def box36647_15_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram183_run0 0 0 4 6 (-139702372770378) true).map Grid.toRows)
private def box36647_15_gram183_right : Option (Grid 11) := box36647_15_gram183_rightRows.map Grid.ofRows
private theorem box36647_15_gram183_right_eq : splitChild? row36647Orientation.signs box36647_15_gram183_run0 0 0 4 6 (-139702372770378) true = box36647_15_gram183_right := by decide +kernel

private def box36647_15_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram183_left.bind (run row36647Orientation.signs 8 0xa96498649254a465426586a4619495649164))).map Grid.toRows)
private def box36647_15_gram184_run0 : Option (Grid 11) := box36647_15_gram184_run0Rows.map Grid.ofRows
private theorem box36647_15_gram184_run0_eq : (box36647_15_gram183_left.bind (run row36647Orientation.signs 8 0xa96498649254a465426586a4619495649164)) = box36647_15_gram184_run0 := by decide +kernel

private def box36647_15_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram184_run0.bind (run row36647Orientation.signs 1 0xa964))).map Grid.toRows)
private def box36647_15_gram184_run8 : Option (Grid 11) := box36647_15_gram184_run8Rows.map Grid.ofRows
private theorem box36647_15_gram184_run8_eq : (box36647_15_gram184_run0.bind (run row36647Orientation.signs 1 0xa964)) = box36647_15_gram184_run8 := by decide +kernel

private theorem box36647_15_gram184_run : box36647_15_gram183_left.bind (run row36647Orientation.signs 9 0xa96498649254a465426586a4619495649164) = box36647_15_gram184_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa96498649254a465426586a4619495649164 box36647_15_gram184_run0_eq (box36647_15_gram184_run8_eq)

private def box36647_15_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram184_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram184_left : Option (Grid 11) := box36647_15_gram184_leftRows.map Grid.ofRows
private theorem box36647_15_gram184_left_eq : splitChild? row36647Orientation.signs box36647_15_gram184_run8 0 0 5 6 (90587810997658) false = box36647_15_gram184_left := by decide +kernel

private def box36647_15_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram184_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram184_right : Option (Grid 11) := box36647_15_gram184_rightRows.map Grid.ofRows
private theorem box36647_15_gram184_right_eq : splitChild? row36647Orientation.signs box36647_15_gram184_run8 0 0 5 6 (90587810997658) true = box36647_15_gram184_right := by decide +kernel

private def box36647_15_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram184_left.bind (run row36647Orientation.signs 8 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a57495a465a26542659564856491646152))).map Grid.toRows)
private def box36647_15_gram185_run0 : Option (Grid 11) := box36647_15_gram185_run0Rows.map Grid.ofRows
private theorem box36647_15_gram185_run0_eq : (box36647_15_gram184_left.bind (run row36647Orientation.signs 8 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a57495a465a26542659564856491646152)) = box36647_15_gram185_run0 := by decide +kernel

private def box36647_15_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram185_run0.bind (run row36647Orientation.signs 8 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a5))).map Grid.toRows)
private def box36647_15_gram185_run8 : Option (Grid 11) := box36647_15_gram185_run8Rows.map Grid.ofRows
private theorem box36647_15_gram185_run8_eq : (box36647_15_gram185_run0.bind (run row36647Orientation.signs 8 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a5)) = box36647_15_gram185_run8 := by decide +kernel

private def box36647_15_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram185_run8.bind (run row36647Orientation.signs 8 0x60526051509770838073809298428742829082a992a67496))).map Grid.toRows)
private def box36647_15_gram185_run16 : Option (Grid 11) := box36647_15_gram185_run16Rows.map Grid.ofRows
private theorem box36647_15_gram185_run16_eq : (box36647_15_gram185_run8.bind (run row36647Orientation.signs 8 0x60526051509770838073809298428742829082a992a67496)) = box36647_15_gram185_run16 := by decide +kernel

private def box36647_15_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram185_run16.bind (run row36647Orientation.signs 4 0x6052605150977083))).map Grid.toRows)
private def box36647_15_gram185_run24 : Option (Grid 11) := box36647_15_gram185_run24Rows.map Grid.ofRows
private theorem box36647_15_gram185_run24_eq : (box36647_15_gram185_run16.bind (run row36647Orientation.signs 4 0x6052605150977083)) = box36647_15_gram185_run24 := by decide +kernel

private theorem box36647_15_gram185_run : box36647_15_gram184_left.bind (run row36647Orientation.signs 28 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a57495a465a26542659564856491646152) = box36647_15_gram185_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a57495a465a26542659564856491646152 box36647_15_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a5 box36647_15_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x60526051509770838073809298428742829082a992a67496 box36647_15_gram185_run16_eq (box36647_15_gram185_run24_eq)))

def box36647_15_gram185 : Tree 11 := .close 28 0x60526051509770838073809298428742829082a992a67496a964765472548092904182a992a682a57495a465a26542659564856491646152
private theorem box36647_15_gram185_checked : box36647_15_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram184_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram185_run (by decide +kernel)

private def box36647_15_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram184_right.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a26542652165956485649164816461526052))).map Grid.toRows)
private def box36647_15_gram186_run0 : Option (Grid 11) := box36647_15_gram186_run0Rows.map Grid.ofRows
private theorem box36647_15_gram186_run0_eq : (box36647_15_gram184_right.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a26542652165956485649164816461526052)) = box36647_15_gram186_run0 := by decide +kernel

private def box36647_15_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram186_run0.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a265))).map Grid.toRows)
private def box36647_15_gram186_run8 : Option (Grid 11) := box36647_15_gram186_run8Rows.map Grid.ofRows
private theorem box36647_15_gram186_run8_eq : (box36647_15_gram186_run0.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a265)) = box36647_15_gram186_run8 := by decide +kernel

private def box36647_15_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram186_run8.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a9647254708374928092))).map Grid.toRows)
private def box36647_15_gram186_run16 : Option (Grid 11) := box36647_15_gram186_run16Rows.map Grid.ofRows
private theorem box36647_15_gram186_run16_eq : (box36647_15_gram186_run8.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a9647254708374928092)) = box36647_15_gram186_run16 := by decide +kernel

private def box36647_15_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram186_run16.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a898647083809290728742))).map Grid.toRows)
private def box36647_15_gram186_run24 : Option (Grid 11) := box36647_15_gram186_run24Rows.map Grid.ofRows
private theorem box36647_15_gram186_run24_eq : (box36647_15_gram186_run16.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a898647083809290728742)) = box36647_15_gram186_run24 := by decide +kernel

private def box36647_15_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram186_run24.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290))).map Grid.toRows)
private def box36647_15_gram186_run32 : Option (Grid 11) := box36647_15_gram186_run32Rows.map Grid.ofRows
private theorem box36647_15_gram186_run32_eq : (box36647_15_gram186_run24.bind (run row36647Orientation.signs 8 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290)) = box36647_15_gram186_run32 := by decide +kernel

private def box36647_15_gram186_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram186_run32.bind (run row36647Orientation.signs 8 0x65216150215050977083807350626052874260518730823050973274))).map Grid.toRows)
private def box36647_15_gram186_run40 : Option (Grid 11) := box36647_15_gram186_run40Rows.map Grid.ofRows
private theorem box36647_15_gram186_run40_eq : (box36647_15_gram186_run32.bind (run row36647Orientation.signs 8 0x65216150215050977083807350626052874260518730823050973274)) = box36647_15_gram186_run40 := by decide +kernel

private def box36647_15_gram186_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram186_run40.bind (run row36647Orientation.signs 6 0x652161502150509770838073))).map Grid.toRows)
private def box36647_15_gram186_run48 : Option (Grid 11) := box36647_15_gram186_run48Rows.map Grid.ofRows
private theorem box36647_15_gram186_run48_eq : (box36647_15_gram186_run40.bind (run row36647Orientation.signs 6 0x652161502150509770838073)) = box36647_15_gram186_run48 := by decide +kernel

private theorem box36647_15_gram186_run : box36647_15_gram184_right.bind (run row36647Orientation.signs 54 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a26542652165956485649164816461526052) = box36647_15_gram186_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a26542652165956485649164816461526052 box36647_15_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a265 box36647_15_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a9647254708374928092 box36647_15_gram186_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a898647083809290728742 box36647_15_gram186_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290 box36647_15_gram186_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x65216150215050977083807350626052874260518730823050973274 box36647_15_gram186_run40_eq (box36647_15_gram186_run48_eq))))))

def box36647_15_gram186 : Tree 11 := .close 54 0x6521615021505097708380735062605287426051873082305097327470838073809243824372907287428290327082a943a89864708380929072874282a992a686a4a964725470837492809287428061904182a982a57495a465a26542652165956485649164816461526052
private theorem box36647_15_gram186_checked : box36647_15_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram184_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram186_run (by decide +kernel)

def box36647_15_gram184 : Tree 11 := .split 9 0xa96498649254a465426586a4619495649164 5 6 (90587810997658) box36647_15_gram185 box36647_15_gram186
private theorem box36647_15_gram184_checked : box36647_15_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram183_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram184_run box36647_15_gram184_left_eq box36647_15_gram184_right_eq box36647_15_gram185_checked box36647_15_gram186_checked

private def box36647_15_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram183_right.bind (run row36647Orientation.signs 8 0x8092904192a682a5a964986486a140616041a4656194856491648164))).map Grid.toRows)
private def box36647_15_gram187_run0 : Option (Grid 11) := box36647_15_gram187_run0Rows.map Grid.ofRows
private theorem box36647_15_gram187_run0_eq : (box36647_15_gram183_right.bind (run row36647Orientation.signs 8 0x8092904192a682a5a964986486a140616041a4656194856491648164)) = box36647_15_gram187_run0 := by decide +kernel

private def box36647_15_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram187_run0.bind (run row36647Orientation.signs 6 0x8092904192a682a5a9649864))).map Grid.toRows)
private def box36647_15_gram187_run8 : Option (Grid 11) := box36647_15_gram187_run8Rows.map Grid.ofRows
private theorem box36647_15_gram187_run8_eq : (box36647_15_gram187_run0.bind (run row36647Orientation.signs 6 0x8092904192a682a5a9649864)) = box36647_15_gram187_run8 := by decide +kernel

private theorem box36647_15_gram187_run : box36647_15_gram183_right.bind (run row36647Orientation.signs 14 0x8092904192a682a5a964986486a140616041a4656194856491648164) = box36647_15_gram187_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x8092904192a682a5a964986486a140616041a4656194856491648164 box36647_15_gram187_run0_eq (box36647_15_gram187_run8_eq)

private def box36647_15_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram187_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram187_left : Option (Grid 11) := box36647_15_gram187_leftRows.map Grid.ofRows
private theorem box36647_15_gram187_left_eq : splitChild? row36647Orientation.signs box36647_15_gram187_run8 0 0 5 6 (90587810997658) false = box36647_15_gram187_left := by decide +kernel

private def box36647_15_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram187_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram187_right : Option (Grid 11) := box36647_15_gram187_rightRows.map Grid.ofRows
private theorem box36647_15_gram187_right_eq : splitChild? row36647Orientation.signs box36647_15_gram187_run8 0 0 5 6 (90587810997658) true = box36647_15_gram187_right := by decide +kernel

private def box36647_15_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram187_left.bind (run row36647Orientation.signs 8 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a2654265a165216595648564916481646152))).map Grid.toRows)
private def box36647_15_gram188_run0 : Option (Grid 11) := box36647_15_gram188_run0Rows.map Grid.ofRows
private theorem box36647_15_gram188_run0_eq : (box36647_15_gram187_left.bind (run row36647Orientation.signs 8 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a2654265a165216595648564916481646152)) = box36647_15_gram188_run0 := by decide +kernel

private def box36647_15_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram188_run0.bind (run row36647Orientation.signs 8 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a265))).map Grid.toRows)
private def box36647_15_gram188_run8 : Option (Grid 11) := box36647_15_gram188_run8Rows.map Grid.ofRows
private theorem box36647_15_gram188_run8_eq : (box36647_15_gram188_run0.bind (run row36647Orientation.signs 8 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a265)) = box36647_15_gram188_run8 := by decide +kernel

private def box36647_15_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram188_run8.bind (run row36647Orientation.signs 8 0x215050977083807387928092506260518290509792a6a9649864725470838092))).map Grid.toRows)
private def box36647_15_gram188_run16 : Option (Grid 11) := box36647_15_gram188_run16Rows.map Grid.ofRows
private theorem box36647_15_gram188_run16_eq : (box36647_15_gram188_run8.bind (run row36647Orientation.signs 8 0x215050977083807387928092506260518290509792a6a9649864725470838092)) = box36647_15_gram188_run16 := by decide +kernel

private def box36647_15_gram188_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram188_run16.bind (run row36647Orientation.signs 8 0x21505097708380738792809250626051))).map Grid.toRows)
private def box36647_15_gram188_run24 : Option (Grid 11) := box36647_15_gram188_run24Rows.map Grid.ofRows
private theorem box36647_15_gram188_run24_eq : (box36647_15_gram188_run16.bind (run row36647Orientation.signs 8 0x21505097708380738792809250626051)) = box36647_15_gram188_run24 := by decide +kernel

private theorem box36647_15_gram188_run : box36647_15_gram187_left.bind (run row36647Orientation.signs 32 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a2654265a165216595648564916481646152) = box36647_15_gram188_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a2654265a165216595648564916481646152 box36647_15_gram188_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a265 box36647_15_gram188_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x215050977083807387928092506260518290509792a6a9649864725470838092 box36647_15_gram188_run16_eq (box36647_15_gram188_run24_eq)))

def box36647_15_gram188 : Tree 11 := .close 32 0x215050977083807387928092506260518290509792a6a9649864725470838092874286a1904192a682a57495a465a2654265a165216595648564916481646152
private theorem box36647_15_gram188_checked : box36647_15_gram188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram187_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram188_run (by decide +kernel)

private def box36647_15_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram187_right.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495a465a2654265a1659564916481646152))).map Grid.toRows)
private def box36647_15_gram189_run0 : Option (Grid 11) := box36647_15_gram189_run0Rows.map Grid.ofRows
private theorem box36647_15_gram189_run0_eq : (box36647_15_gram187_right.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495a465a2654265a1659564916481646152)) = box36647_15_gram189_run0 := by decide +kernel

private def box36647_15_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram189_run0.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495))).map Grid.toRows)
private def box36647_15_gram189_run8 : Option (Grid 11) := box36647_15_gram189_run8Rows.map Grid.ofRows
private theorem box36647_15_gram189_run8_eq : (box36647_15_gram189_run0.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495)) = box36647_15_gram189_run8 := by decide +kernel

private def box36647_15_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram189_run8.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742))).map Grid.toRows)
private def box36647_15_gram189_run16 : Option (Grid 11) := box36647_15_gram189_run16Rows.map Grid.ofRows
private theorem box36647_15_gram189_run16_eq : (box36647_15_gram189_run8.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742)) = box36647_15_gram189_run16 := by decide +kernel

private def box36647_15_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram189_run16.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a5))).map Grid.toRows)
private def box36647_15_gram189_run24 : Option (Grid 11) := box36647_15_gram189_run24Rows.map Grid.ofRows
private theorem box36647_15_gram189_run24_eq : (box36647_15_gram189_run16.bind (run row36647Orientation.signs 8 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a5)) = box36647_15_gram189_run24 := by decide +kernel

private def box36647_15_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram189_run24.bind (run row36647Orientation.signs 8 0x6073605263a1a3817690816031203297509770838073))).map Grid.toRows)
private def box36647_15_gram189_run32 : Option (Grid 11) := box36647_15_gram189_run32Rows.map Grid.ofRows
private theorem box36647_15_gram189_run32_eq : (box36647_15_gram189_run24.bind (run row36647Orientation.signs 8 0x6073605263a1a3817690816031203297509770838073)) = box36647_15_gram189_run32 := by decide +kernel

private def box36647_15_gram189_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram189_run32.bind (run row36647Orientation.signs 3 0x6073605263a1))).map Grid.toRows)
private def box36647_15_gram189_run40 : Option (Grid 11) := box36647_15_gram189_run40Rows.map Grid.ofRows
private theorem box36647_15_gram189_run40_eq : (box36647_15_gram189_run32.bind (run row36647Orientation.signs 3 0x6073605263a1)) = box36647_15_gram189_run40 := by decide +kernel

private theorem box36647_15_gram189_run : box36647_15_gram187_right.bind (run row36647Orientation.signs 43 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495a465a2654265a1659564916481646152) = box36647_15_gram189_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495a465a2654265a1659564916481646152 box36647_15_gram189_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495 box36647_15_gram189_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742 box36647_15_gram189_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a5 box36647_15_gram189_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x6073605263a1a3817690816031203297509770838073 box36647_15_gram189_run32_eq (box36647_15_gram189_run40_eq)))))

def box36647_15_gram189 : Tree 11 := .close 43 0x6073605263a1a381769081603120329750977083807387929382605282903270509792a682a59075a964986485647254708380928742504286a19041829082a992a682a57495a465a2654265a1659564916481646152
private theorem box36647_15_gram189_checked : box36647_15_gram189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram187_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram189_run (by decide +kernel)

def box36647_15_gram187 : Tree 11 := .split 14 0x8092904192a682a5a964986486a140616041a4656194856491648164 5 6 (90587810997658) box36647_15_gram188 box36647_15_gram189
private theorem box36647_15_gram187_checked : box36647_15_gram187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram183_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram187_run box36647_15_gram187_left_eq box36647_15_gram187_right_eq box36647_15_gram188_checked box36647_15_gram189_checked

def box36647_15_gram183 : Tree 11 := .split 5 0x86a4a465605240515041 4 6 (-139702372770378) box36647_15_gram184 box36647_15_gram187
private theorem box36647_15_gram183_checked : box36647_15_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram182_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram183_run box36647_15_gram183_left_eq box36647_15_gram183_right_eq box36647_15_gram184_checked box36647_15_gram187_checked

private def box36647_15_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram182_right.bind (run row36647Orientation.signs 7 0x4051502192542154426595644251))).map Grid.toRows)
private def box36647_15_gram190_run0 : Option (Grid 11) := box36647_15_gram190_run0Rows.map Grid.ofRows
private theorem box36647_15_gram190_run0_eq : (box36647_15_gram182_right.bind (run row36647Orientation.signs 7 0x4051502192542154426595644251)) = box36647_15_gram190_run0 := by decide +kernel

private theorem box36647_15_gram190_run : box36647_15_gram182_right.bind (run row36647Orientation.signs 7 0x4051502192542154426595644251) = box36647_15_gram190_run0 :=
  box36647_15_gram190_run0_eq

private def box36647_15_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram190_run0 0 0 4 6 (-139702372770378) false).map Grid.toRows)
private def box36647_15_gram190_left : Option (Grid 11) := box36647_15_gram190_leftRows.map Grid.ofRows
private theorem box36647_15_gram190_left_eq : splitChild? row36647Orientation.signs box36647_15_gram190_run0 0 0 4 6 (-139702372770378) false = box36647_15_gram190_left := by decide +kernel

private def box36647_15_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram190_run0 0 0 4 6 (-139702372770378) true).map Grid.toRows)
private def box36647_15_gram190_right : Option (Grid 11) := box36647_15_gram190_rightRows.map Grid.ofRows
private theorem box36647_15_gram190_right_eq : splitChild? row36647Orientation.signs box36647_15_gram190_run0 0 0 4 6 (-139702372770378) true = box36647_15_gram190_right := by decide +kernel

private def box36647_15_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram190_left.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a964926492547254904182a57495a465956485649164))).map Grid.toRows)
private def box36647_15_gram191_run0 : Option (Grid 11) := box36647_15_gram191_run0Rows.map Grid.ofRows
private theorem box36647_15_gram191_run0_eq : (box36647_15_gram190_left.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a964926492547254904182a57495a465956485649164)) = box36647_15_gram191_run0 := by decide +kernel

private def box36647_15_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram191_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a96492649254))).map Grid.toRows)
private def box36647_15_gram191_run8 : Option (Grid 11) := box36647_15_gram191_run8Rows.map Grid.ofRows
private theorem box36647_15_gram191_run8_eq : (box36647_15_gram191_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a96492649254)) = box36647_15_gram191_run8 := by decide +kernel

private def box36647_15_gram191_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram191_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280929072874274517120725471547083827380737492809287427254827374928742))).map Grid.toRows)
private def box36647_15_gram191_run16 : Option (Grid 11) := box36647_15_gram191_run16Rows.map Grid.ofRows
private theorem box36647_15_gram191_run16_eq : (box36647_15_gram191_run8.bind (run row36647Orientation.signs 8 0x7210715470838073749280929072874274517120725471547083827380737492809287427254827374928742)) = box36647_15_gram191_run16 := by decide +kernel

private def box36647_15_gram191_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram191_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745171207254715470838273))).map Grid.toRows)
private def box36647_15_gram191_run24 : Option (Grid 11) := box36647_15_gram191_run24Rows.map Grid.ofRows
private theorem box36647_15_gram191_run24_eq : (box36647_15_gram191_run16.bind (run row36647Orientation.signs 8 0x72107154708380737492809290728742745171207254715470838273)) = box36647_15_gram191_run24 := by decide +kernel

private def box36647_15_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram191_run24.bind (run row36647Orientation.signs 6 0x721071547083807374928092))).map Grid.toRows)
private def box36647_15_gram191_run32 : Option (Grid 11) := box36647_15_gram191_run32Rows.map Grid.ofRows
private theorem box36647_15_gram191_run32_eq : (box36647_15_gram191_run24.bind (run row36647Orientation.signs 6 0x721071547083807374928092)) = box36647_15_gram191_run32 := by decide +kernel

private theorem box36647_15_gram191_run : box36647_15_gram190_left.bind (run row36647Orientation.signs 38 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a964926492547254904182a57495a465956485649164) = box36647_15_gram191_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a964926492547254904182a57495a465956485649164 box36647_15_gram191_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a96492649254 box36647_15_gram191_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x7210715470838073749280929072874274517120725471547083827380737492809287427254827374928742 box36647_15_gram191_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x72107154708380737492809290728742745171207254715470838273 box36647_15_gram191_run24_eq (box36647_15_gram191_run32_eq))))

def box36647_15_gram191 : Tree 11 := .close 38 0x721071547083807374928092907287427451712072547154708382738073749280928742725482737492874282a998647254749286a4a964926492547254904182a57495a465956485649164
private theorem box36647_15_gram191_checked : box36647_15_gram191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram190_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram191_run (by decide +kernel)

private def box36647_15_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram190_right.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a96498649564856492649164615461526542))).map Grid.toRows)
private def box36647_15_gram192_run0 : Option (Grid 11) := box36647_15_gram192_run0Rows.map Grid.ofRows
private theorem box36647_15_gram192_run0_eq : (box36647_15_gram190_right.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a96498649564856492649164615461526542)) = box36647_15_gram192_run0 := by decide +kernel

private def box36647_15_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram192_run0.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a964))).map Grid.toRows)
private def box36647_15_gram192_run8 : Option (Grid 11) := box36647_15_gram192_run8Rows.map Grid.ofRows
private theorem box36647_15_gram192_run8_eq : (box36647_15_gram192_run0.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a964)) = box36647_15_gram192_run8 := by decide +kernel

private def box36647_15_gram192_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram192_run8.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a45298428742904150214021))).map Grid.toRows)
private def box36647_15_gram192_run16 : Option (Grid 11) := box36647_15_gram192_run16Rows.map Grid.ofRows
private theorem box36647_15_gram192_run16_eq : (box36647_15_gram192_run8.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a45298428742904150214021)) = box36647_15_gram192_run16 := by decide +kernel

private def box36647_15_gram192_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram192_run16.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a9649264725471547083))).map Grid.toRows)
private def box36647_15_gram192_run24 : Option (Grid 11) := box36647_15_gram192_run24Rows.map Grid.ofRows
private theorem box36647_15_gram192_run24_eq : (box36647_15_gram192_run16.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290712082a95097a9649264725471547083)) = box36647_15_gram192_run24 := by decide +kernel

private def box36647_15_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram192_run24.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290))).map Grid.toRows)
private def box36647_15_gram192_run32 : Option (Grid 11) := box36647_15_gram192_run32Rows.map Grid.ofRows
private theorem box36647_15_gram192_run32_eq : (box36647_15_gram192_run24.bind (run row36647Orientation.signs 8 0x807387928092907298428742745170518290)) = box36647_15_gram192_run32 := by decide +kernel

private def box36647_15_gram192_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram192_run32.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_15_gram192_run40 : Option (Grid 11) := box36647_15_gram192_run40Rows.map Grid.ofRows
private theorem box36647_15_gram192_run40_eq : (box36647_15_gram192_run32.bind (run row36647Orientation.signs 1 0x8073)) = box36647_15_gram192_run40 := by decide +kernel

private theorem box36647_15_gram192_run : box36647_15_gram190_right.bind (run row36647Orientation.signs 41 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a96498649564856492649164615461526542) = box36647_15_gram192_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a96498649564856492649164615461526542 box36647_15_gram192_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a964 box36647_15_gram192_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a45298428742904150214021 box36647_15_gram192_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x807387928092907298428742745170518290712082a95097a9649264725471547083 box36647_15_gram192_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x807387928092907298428742745170518290 box36647_15_gram192_run32_eq (box36647_15_gram192_run40_eq)))))

def box36647_15_gram192 : Tree 11 := .close 41 0x807387928092907298428742745170518290712082a95097a964926472547154708374928092a4529842874290415021402182a921a682a57495a2654265a165a96498649564856492649164615461526542
private theorem box36647_15_gram192_checked : box36647_15_gram192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram190_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram192_run (by decide +kernel)

def box36647_15_gram190 : Tree 11 := .split 7 0x4051502192542154426595644251 4 6 (-139702372770378) box36647_15_gram191 box36647_15_gram192
private theorem box36647_15_gram190_checked : box36647_15_gram190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram182_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram190_run box36647_15_gram190_left_eq box36647_15_gram190_right_eq box36647_15_gram191_checked box36647_15_gram192_checked

def box36647_15_gram182 : Tree 11 := .split 6 0x86a45021a465a26521656152 4 5 (16915968338578) box36647_15_gram183 box36647_15_gram190
theorem box36647_15_gram182_checked : box36647_15_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram168_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram182_run box36647_15_gram182_left_eq box36647_15_gram182_right_eq box36647_15_gram183_checked box36647_15_gram190_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
