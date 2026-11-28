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
private def box36647_15_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram773_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_15_gram774_run0 : Option (Grid 11) := box36647_15_gram774_run0Rows.map Grid.ofRows
private theorem box36647_15_gram774_run0_eq : (box36647_15_gram773_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_15_gram774_run0 := by decide +kernel

private theorem box36647_15_gram774_run : box36647_15_gram773_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_15_gram774_run0 :=
  box36647_15_gram774_run0_eq

private def box36647_15_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram774_run0 0 0 4 5 (29194608781758) false).map Grid.toRows)
private def box36647_15_gram774_left : Option (Grid 11) := box36647_15_gram774_leftRows.map Grid.ofRows
private theorem box36647_15_gram774_left_eq : splitChild? row36647Orientation.signs box36647_15_gram774_run0 0 0 4 5 (29194608781758) false = box36647_15_gram774_left := by decide +kernel

private def box36647_15_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram774_run0 0 0 4 5 (29194608781758) true).map Grid.toRows)
private def box36647_15_gram774_right : Option (Grid 11) := box36647_15_gram774_rightRows.map Grid.ofRows
private theorem box36647_15_gram774_right_eq : splitChild? row36647Orientation.signs box36647_15_gram774_run0 0 0 4 5 (29194608781758) true = box36647_15_gram774_right := by decide +kernel

private def box36647_15_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram774_left.bind (run row36647Orientation.signs 4 0x6152215442659154))).map Grid.toRows)
private def box36647_15_gram775_run0 : Option (Grid 11) := box36647_15_gram775_run0Rows.map Grid.ofRows
private theorem box36647_15_gram775_run0_eq : (box36647_15_gram774_left.bind (run row36647Orientation.signs 4 0x6152215442659154)) = box36647_15_gram775_run0 := by decide +kernel

private theorem box36647_15_gram775_run : box36647_15_gram774_left.bind (run row36647Orientation.signs 4 0x6152215442659154) = box36647_15_gram775_run0 :=
  box36647_15_gram775_run0_eq

private def box36647_15_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram775_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram775_left : Option (Grid 11) := box36647_15_gram775_leftRows.map Grid.ofRows
private theorem box36647_15_gram775_left_eq : splitChild? row36647Orientation.signs box36647_15_gram775_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram775_left := by decide +kernel

private def box36647_15_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram775_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram775_right : Option (Grid 11) := box36647_15_gram775_rightRows.map Grid.ofRows
private theorem box36647_15_gram775_right_eq : splitChild? row36647Orientation.signs box36647_15_gram775_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram775_right := by decide +kernel

private def box36647_15_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram775_left.bind (run row36647Orientation.signs 2 0x21a66194))).map Grid.toRows)
private def box36647_15_gram776_run0 : Option (Grid 11) := box36647_15_gram776_run0Rows.map Grid.ofRows
private theorem box36647_15_gram776_run0_eq : (box36647_15_gram775_left.bind (run row36647Orientation.signs 2 0x21a66194)) = box36647_15_gram776_run0 := by decide +kernel

private theorem box36647_15_gram776_run : box36647_15_gram775_left.bind (run row36647Orientation.signs 2 0x21a66194) = box36647_15_gram776_run0 :=
  box36647_15_gram776_run0_eq

private def box36647_15_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram776_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram776_left : Option (Grid 11) := box36647_15_gram776_leftRows.map Grid.ofRows
private theorem box36647_15_gram776_left_eq : splitChild? row36647Orientation.signs box36647_15_gram776_run0 0 0 5 6 (127423732327198) false = box36647_15_gram776_left := by decide +kernel

private def box36647_15_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram776_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram776_right : Option (Grid 11) := box36647_15_gram776_rightRows.map Grid.ofRows
private theorem box36647_15_gram776_right_eq : splitChild? row36647Orientation.signs box36647_15_gram776_run0 0 0 5 6 (127423732327198) true = box36647_15_gram776_right := by decide +kernel

private def box36647_15_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram776_left.bind (run row36647Orientation.signs 8 0x86a48194615243a8a4652165619491646152))).map Grid.toRows)
private def box36647_15_gram777_run0 : Option (Grid 11) := box36647_15_gram777_run0Rows.map Grid.ofRows
private theorem box36647_15_gram777_run0_eq : (box36647_15_gram776_left.bind (run row36647Orientation.signs 8 0x86a48194615243a8a4652165619491646152)) = box36647_15_gram777_run0 := by decide +kernel

private def box36647_15_gram777_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram777_run0.bind (run row36647Orientation.signs 1 0x86a4))).map Grid.toRows)
private def box36647_15_gram777_run8 : Option (Grid 11) := box36647_15_gram777_run8Rows.map Grid.ofRows
private theorem box36647_15_gram777_run8_eq : (box36647_15_gram777_run0.bind (run row36647Orientation.signs 1 0x86a4)) = box36647_15_gram777_run8 := by decide +kernel

private theorem box36647_15_gram777_run : box36647_15_gram776_left.bind (run row36647Orientation.signs 9 0x86a48194615243a8a4652165619491646152) = box36647_15_gram777_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a48194615243a8a4652165619491646152 box36647_15_gram777_run0_eq (box36647_15_gram777_run8_eq)

private def box36647_15_gram777_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram777_run8 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram777_left : Option (Grid 11) := box36647_15_gram777_leftRows.map Grid.ofRows
private theorem box36647_15_gram777_left_eq : splitChild? row36647Orientation.signs box36647_15_gram777_run8 0 0 4 5 (16915968338578) false = box36647_15_gram777_left := by decide +kernel

private def box36647_15_gram777_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram777_run8 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram777_right : Option (Grid 11) := box36647_15_gram777_rightRows.map Grid.ofRows
private theorem box36647_15_gram777_right_eq : splitChild? row36647Orientation.signs box36647_15_gram777_run8 0 0 4 5 (16915968338578) true = box36647_15_gram777_right := by decide +kernel

private def box36647_15_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram777_left.bind (run row36647Orientation.signs 6 0x405242656052425140515041))).map Grid.toRows)
private def box36647_15_gram778_run0 : Option (Grid 11) := box36647_15_gram778_run0Rows.map Grid.ofRows
private theorem box36647_15_gram778_run0_eq : (box36647_15_gram777_left.bind (run row36647Orientation.signs 6 0x405242656052425140515041)) = box36647_15_gram778_run0 := by decide +kernel

private theorem box36647_15_gram778_run : box36647_15_gram777_left.bind (run row36647Orientation.signs 6 0x405242656052425140515041) = box36647_15_gram778_run0 :=
  box36647_15_gram778_run0_eq

private def box36647_15_gram778_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram778_run0 0 0 4 6 (-139702372770378) false).map Grid.toRows)
private def box36647_15_gram778_left : Option (Grid 11) := box36647_15_gram778_leftRows.map Grid.ofRows
private theorem box36647_15_gram778_left_eq : splitChild? row36647Orientation.signs box36647_15_gram778_run0 0 0 4 6 (-139702372770378) false = box36647_15_gram778_left := by decide +kernel

private def box36647_15_gram778_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram778_run0 0 0 4 6 (-139702372770378) true).map Grid.toRows)
private def box36647_15_gram778_right : Option (Grid 11) := box36647_15_gram778_rightRows.map Grid.ofRows
private theorem box36647_15_gram778_right_eq : splitChild? row36647Orientation.signs box36647_15_gram778_run0 0 0 4 6 (-139702372770378) true = box36647_15_gram778_right := by decide +kernel

private def box36647_15_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram778_left.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_15_gram779_run0 : Option (Grid 11) := box36647_15_gram779_run0Rows.map Grid.ofRows
private theorem box36647_15_gram779_run0_eq : (box36647_15_gram778_left.bind (run row36647Orientation.signs 1 0x6194)) = box36647_15_gram779_run0 := by decide +kernel

private theorem box36647_15_gram779_run : box36647_15_gram778_left.bind (run row36647Orientation.signs 1 0x6194) = box36647_15_gram779_run0 :=
  box36647_15_gram779_run0_eq

private def box36647_15_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram779_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram779_left : Option (Grid 11) := box36647_15_gram779_leftRows.map Grid.ofRows
private theorem box36647_15_gram779_left_eq : splitChild? row36647Orientation.signs box36647_15_gram779_run0 0 0 5 6 (115145091884018) false = box36647_15_gram779_left := by decide +kernel

private def box36647_15_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram779_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram779_right : Option (Grid 11) := box36647_15_gram779_rightRows.map Grid.ofRows
private theorem box36647_15_gram779_right_eq : splitChild? row36647Orientation.signs box36647_15_gram779_run0 0 0 5 6 (115145091884018) true = box36647_15_gram779_right := by decide +kernel

private def box36647_15_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram779_left.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a16521659564916481646152a05260525061))).map Grid.toRows)
private def box36647_15_gram780_run0 : Option (Grid 11) := box36647_15_gram780_run0Rows.map Grid.ofRows
private theorem box36647_15_gram780_run0_eq : (box36647_15_gram779_left.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a16521659564916481646152a05260525061)) = box36647_15_gram780_run0 := by decide +kernel

private def box36647_15_gram780_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run0.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a165))).map Grid.toRows)
private def box36647_15_gram780_run8 : Option (Grid 11) := box36647_15_gram780_run8Rows.map Grid.ofRows
private theorem box36647_15_gram780_run8_eq : (box36647_15_gram780_run0.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a165)) = box36647_15_gram780_run8 := by decide +kernel

private def box36647_15_gram780_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run8.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a964876476547254))).map Grid.toRows)
private def box36647_15_gram780_run16 : Option (Grid 11) := box36647_15_gram780_run16Rows.map Grid.ofRows
private theorem box36647_15_gram780_run16_eq : (box36647_15_gram780_run8.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a964876476547254)) = box36647_15_gram780_run16 := by decide +kernel

private def box36647_15_gram780_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run16.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061))).map Grid.toRows)
private def box36647_15_gram780_run24 : Option (Grid 11) := box36647_15_gram780_run24Rows.map Grid.ofRows
private theorem box36647_15_gram780_run24_eq : (box36647_15_gram780_run16.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061)) = box36647_15_gram780_run24 := by decide +kernel

private def box36647_15_gram780_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run24.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092))).map Grid.toRows)
private def box36647_15_gram780_run32 : Option (Grid 11) := box36647_15_gram780_run32Rows.map Grid.ofRows
private theorem box36647_15_gram780_run32_eq : (box36647_15_gram780_run24.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092)) = box36647_15_gram780_run32 := by decide +kernel

private def box36647_15_gram780_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run32.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a098325470838073438243728742823031205397327480739382))).map Grid.toRows)
private def box36647_15_gram780_run40 : Option (Grid 11) := box36647_15_gram780_run40Rows.map Grid.ofRows
private theorem box36647_15_gram780_run40_eq : (box36647_15_gram780_run32.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a098325470838073438243728742823031205397327480739382)) = box36647_15_gram780_run40 := by decide +kernel

private def box36647_15_gram780_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run40.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382))).map Grid.toRows)
private def box36647_15_gram780_run48 : Option (Grid 11) := box36647_15_gram780_run48Rows.map Grid.ofRows
private theorem box36647_15_gram780_run48_eq : (box36647_15_gram780_run40.bind (run row36647Orientation.signs 8 0xa78287428732a79082303210a0983254708380734382)) = box36647_15_gram780_run48 := by decide +kernel

private def box36647_15_gram780_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram780_run48.bind (run row36647Orientation.signs 3 0xa78287428732))).map Grid.toRows)
private def box36647_15_gram780_run56 : Option (Grid 11) := box36647_15_gram780_run56Rows.map Grid.ofRows
private theorem box36647_15_gram780_run56_eq : (box36647_15_gram780_run48.bind (run row36647Orientation.signs 3 0xa78287428732)) = box36647_15_gram780_run56 := by decide +kernel

private theorem box36647_15_gram780_run : box36647_15_gram779_left.bind (run row36647Orientation.signs 59 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a16521659564916481646152a05260525061) = box36647_15_gram780_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a16521659564916481646152a05260525061 box36647_15_gram780_run0_eq (run_from_eq row36647Orientation.signs 8 43 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a165 box36647_15_gram780_run8_eq (run_from_eq row36647Orientation.signs 8 35 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a964876476547254 box36647_15_gram780_run16_eq (run_from_eq row36647Orientation.signs 8 27 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061 box36647_15_gram780_run24_eq (run_from_eq row36647Orientation.signs 8 19 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092 box36647_15_gram780_run32_eq (run_from_eq row36647Orientation.signs 8 11 0xa78287428732a79082303210a098325470838073438243728742823031205397327480739382 box36647_15_gram780_run40_eq (run_from_eq row36647Orientation.signs 8 3 0xa78287428732a79082303210a0983254708380734382 box36647_15_gram780_run48_eq (box36647_15_gram780_run56_eq)))))))

def box36647_15_gram780 : Tree 11 := .close 59 0xa78287428732a79082303210a0983254708380734382437287428230312053973274807393824382a072874282903270708382738092327082a99864876470838273a0618061904192a6a76586a4a96487647654725486a1406182a57495a465a2654265a16521659564916481646152a05260525061
private theorem box36647_15_gram780_checked : box36647_15_gram780.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram779_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram780_run (by decide +kernel)

private def box36647_15_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram779_right.bind (run row36647Orientation.signs 8 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a2654265a165216595649164816461526052))).map Grid.toRows)
private def box36647_15_gram781_run0 : Option (Grid 11) := box36647_15_gram781_run0Rows.map Grid.ofRows
private theorem box36647_15_gram781_run0_eq : (box36647_15_gram779_right.bind (run row36647Orientation.signs 8 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a2654265a165216595649164816461526052)) = box36647_15_gram781_run0 := by decide +kernel

private def box36647_15_gram781_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram781_run0.bind (run row36647Orientation.signs 8 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a265))).map Grid.toRows)
private def box36647_15_gram781_run8 : Option (Grid 11) := box36647_15_gram781_run8Rows.map Grid.ofRows
private theorem box36647_15_gram781_run8_eq : (box36647_15_gram781_run0.bind (run row36647Orientation.signs 8 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a265)) = box36647_15_gram781_run8 := by decide +kernel

private def box36647_15_gram781_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram781_run8.bind (run row36647Orientation.signs 8 0x821080a9a098986481648061904186a4a084a964))).map Grid.toRows)
private def box36647_15_gram781_run16 : Option (Grid 11) := box36647_15_gram781_run16Rows.map Grid.ofRows
private theorem box36647_15_gram781_run16_eq : (box36647_15_gram781_run8.bind (run row36647Orientation.signs 8 0x821080a9a098986481648061904186a4a084a964)) = box36647_15_gram781_run16 := by decide +kernel

private def box36647_15_gram781_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram781_run16.bind (run row36647Orientation.signs 2 0x821080a9))).map Grid.toRows)
private def box36647_15_gram781_run24 : Option (Grid 11) := box36647_15_gram781_run24Rows.map Grid.ofRows
private theorem box36647_15_gram781_run24_eq : (box36647_15_gram781_run16.bind (run row36647Orientation.signs 2 0x821080a9)) = box36647_15_gram781_run24 := by decide +kernel

private theorem box36647_15_gram781_run : box36647_15_gram779_right.bind (run row36647Orientation.signs 26 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a2654265a165216595649164816461526052) = box36647_15_gram781_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a2654265a165216595649164816461526052 box36647_15_gram781_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a265 box36647_15_gram781_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x821080a9a098986481648061904186a4a084a964 box36647_15_gram781_run16_eq (box36647_15_gram781_run24_eq)))

private def box36647_15_gram781_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram781_run24 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram781_left : Option (Grid 11) := box36647_15_gram781_leftRows.map Grid.ofRows
private theorem box36647_15_gram781_left_eq : splitChild? row36647Orientation.signs box36647_15_gram781_run24 0 0 4 5 (10776648116988) false = box36647_15_gram781_left := by decide +kernel

private def box36647_15_gram781_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram781_run24 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram781_right : Option (Grid 11) := box36647_15_gram781_rightRows.map Grid.ofRows
private theorem box36647_15_gram781_right_eq : splitChild? row36647Orientation.signs box36647_15_gram781_run24 0 0 4 5 (10776648116988) true = box36647_15_gram781_right := by decide +kernel

private def box36647_15_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram781_left.bind (run row36647Orientation.signs 8 0xa120a098807387428290421082a990867495426540659564925460525041))).map Grid.toRows)
private def box36647_15_gram782_run0 : Option (Grid 11) := box36647_15_gram782_run0Rows.map Grid.ofRows
private theorem box36647_15_gram782_run0_eq : (box36647_15_gram781_left.bind (run row36647Orientation.signs 8 0xa120a098807387428290421082a990867495426540659564925460525041)) = box36647_15_gram782_run0 := by decide +kernel

private def box36647_15_gram782_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram782_run0.bind (run row36647Orientation.signs 7 0xa120a098807387428290421082a9))).map Grid.toRows)
private def box36647_15_gram782_run8 : Option (Grid 11) := box36647_15_gram782_run8Rows.map Grid.ofRows
private theorem box36647_15_gram782_run8_eq : (box36647_15_gram782_run0.bind (run row36647Orientation.signs 7 0xa120a098807387428290421082a9)) = box36647_15_gram782_run8 := by decide +kernel

private theorem box36647_15_gram782_run : box36647_15_gram781_left.bind (run row36647Orientation.signs 15 0xa120a098807387428290421082a990867495426540659564925460525041) = box36647_15_gram782_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa120a098807387428290421082a990867495426540659564925460525041 box36647_15_gram782_run0_eq (box36647_15_gram782_run8_eq)

def box36647_15_gram782 : Tree 11 := .close 15 0xa120a098807387428290421082a990867495426540659564925460525041
private theorem box36647_15_gram782_checked : box36647_15_gram782.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram781_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram782_run (by decide +kernel)

private def box36647_15_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram781_right.bind (run row36647Orientation.signs 8 0x90a8a065507490547083807350626052874260a15061406160418290821082a974954265a165956481649254725461544251))).map Grid.toRows)
private def box36647_15_gram783_run0 : Option (Grid 11) := box36647_15_gram783_run0Rows.map Grid.ofRows
private theorem box36647_15_gram783_run0_eq : (box36647_15_gram781_right.bind (run row36647Orientation.signs 8 0x90a8a065507490547083807350626052874260a15061406160418290821082a974954265a165956481649254725461544251)) = box36647_15_gram783_run0 := by decide +kernel

private def box36647_15_gram783_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram783_run0.bind (run row36647Orientation.signs 8 0x90a8a065507490547083807350626052874260a15061406160418290821082a97495))).map Grid.toRows)
private def box36647_15_gram783_run8 : Option (Grid 11) := box36647_15_gram783_run8Rows.map Grid.ofRows
private theorem box36647_15_gram783_run8_eq : (box36647_15_gram783_run0.bind (run row36647Orientation.signs 8 0x90a8a065507490547083807350626052874260a15061406160418290821082a97495)) = box36647_15_gram783_run8 := by decide +kernel

private def box36647_15_gram783_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram783_run8.bind (run row36647Orientation.signs 8 0x90a8a0655074905470838073506260528742))).map Grid.toRows)
private def box36647_15_gram783_run16 : Option (Grid 11) := box36647_15_gram783_run16Rows.map Grid.ofRows
private theorem box36647_15_gram783_run16_eq : (box36647_15_gram783_run8.bind (run row36647Orientation.signs 8 0x90a8a0655074905470838073506260528742)) = box36647_15_gram783_run16 := by decide +kernel

private def box36647_15_gram783_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram783_run16.bind (run row36647Orientation.signs 1 0x90a8))).map Grid.toRows)
private def box36647_15_gram783_run24 : Option (Grid 11) := box36647_15_gram783_run24Rows.map Grid.ofRows
private theorem box36647_15_gram783_run24_eq : (box36647_15_gram783_run16.bind (run row36647Orientation.signs 1 0x90a8)) = box36647_15_gram783_run24 := by decide +kernel

private theorem box36647_15_gram783_run : box36647_15_gram781_right.bind (run row36647Orientation.signs 25 0x90a8a065507490547083807350626052874260a15061406160418290821082a974954265a165956481649254725461544251) = box36647_15_gram783_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x90a8a065507490547083807350626052874260a15061406160418290821082a974954265a165956481649254725461544251 box36647_15_gram783_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x90a8a065507490547083807350626052874260a15061406160418290821082a97495 box36647_15_gram783_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x90a8a0655074905470838073506260528742 box36647_15_gram783_run16_eq (box36647_15_gram783_run24_eq)))

def box36647_15_gram783 : Tree 11 := .close 25 0x90a8a065507490547083807350626052874260a15061406160418290821082a974954265a165956481649254725461544251
private theorem box36647_15_gram783_checked : box36647_15_gram783.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram781_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram783_run (by decide +kernel)

def box36647_15_gram781 : Tree 11 := .split 26 0x821080a9a098986481648061904186a4a084a964a05250428061506140617495a465a2654265a165216595649164816461526052 4 5 (10776648116988) box36647_15_gram782 box36647_15_gram783
private theorem box36647_15_gram781_checked : box36647_15_gram781.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram779_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram781_run box36647_15_gram781_left_eq box36647_15_gram781_right_eq box36647_15_gram782_checked box36647_15_gram783_checked

def box36647_15_gram779 : Tree 11 := .split 1 0x6194 5 6 (115145091884018) box36647_15_gram780 box36647_15_gram781
private theorem box36647_15_gram779_checked : box36647_15_gram779.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram778_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram779_run box36647_15_gram779_left_eq box36647_15_gram779_right_eq box36647_15_gram780_checked box36647_15_gram781_checked

private def box36647_15_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram778_right.bind (run row36647Orientation.signs 3 0x604186a46194))).map Grid.toRows)
private def box36647_15_gram784_run0 : Option (Grid 11) := box36647_15_gram784_run0Rows.map Grid.ofRows
private theorem box36647_15_gram784_run0_eq : (box36647_15_gram778_right.bind (run row36647Orientation.signs 3 0x604186a46194)) = box36647_15_gram784_run0 := by decide +kernel

private theorem box36647_15_gram784_run : box36647_15_gram778_right.bind (run row36647Orientation.signs 3 0x604186a46194) = box36647_15_gram784_run0 :=
  box36647_15_gram784_run0_eq

private def box36647_15_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram784_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram784_left : Option (Grid 11) := box36647_15_gram784_leftRows.map Grid.ofRows
private theorem box36647_15_gram784_left_eq : splitChild? row36647Orientation.signs box36647_15_gram784_run0 0 0 5 6 (115145091884018) false = box36647_15_gram784_left := by decide +kernel

private def box36647_15_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram784_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram784_right : Option (Grid 11) := box36647_15_gram784_rightRows.map Grid.ofRows
private theorem box36647_15_gram784_right_eq : splitChild? row36647Orientation.signs box36647_15_gram784_run0 0 0 5 6 (115145091884018) true = box36647_15_gram784_right := by decide +kernel

private def box36647_15_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram784_left.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a2654265a165216595648564916481646152))).map Grid.toRows)
private def box36647_15_gram785_run0 : Option (Grid 11) := box36647_15_gram785_run0Rows.map Grid.ofRows
private theorem box36647_15_gram785_run0_eq : (box36647_15_gram784_left.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a2654265a165216595648564916481646152)) = box36647_15_gram785_run0 := by decide +kernel

private def box36647_15_gram785_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run0.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a265))).map Grid.toRows)
private def box36647_15_gram785_run8 : Option (Grid 11) := box36647_15_gram785_run8Rows.map Grid.ofRows
private theorem box36647_15_gram785_run8_eq : (box36647_15_gram785_run0.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a265)) = box36647_15_gram785_run8 := by decide +kernel

private def box36647_15_gram785_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run8.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061))).map Grid.toRows)
private def box36647_15_gram785_run16 : Option (Grid 11) := box36647_15_gram785_run16Rows.map Grid.ofRows
private theorem box36647_15_gram785_run16_eq : (box36647_15_gram785_run8.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061)) = box36647_15_gram785_run16 := by decide +kernel

private def box36647_15_gram785_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run16.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a9649864725460547083))).map Grid.toRows)
private def box36647_15_gram785_run24 : Option (Grid 11) := box36647_15_gram785_run24Rows.map Grid.ofRows
private theorem box36647_15_gram785_run24_eq : (box36647_15_gram785_run16.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a9649864725460547083)) = box36647_15_gram785_run24 := by decide +kernel

private def box36647_15_gram785_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run24.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a381957032707450873082303120421032977254605470838073809293825062874250614061829032704210))).map Grid.toRows)
private def box36647_15_gram785_run32 : Option (Grid 11) := box36647_15_gram785_run32Rows.map Grid.ofRows
private theorem box36647_15_gram785_run32_eq : (box36647_15_gram785_run24.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a381957032707450873082303120421032977254605470838073809293825062874250614061829032704210)) = box36647_15_gram785_run32 := by decide +kernel

private def box36647_15_gram785_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run32.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a3819570327074508730823031204210329772546054708380738092))).map Grid.toRows)
private def box36647_15_gram785_run40 : Option (Grid 11) := box36647_15_gram785_run40Rows.map Grid.ofRows
private theorem box36647_15_gram785_run40_eq : (box36647_15_gram785_run32.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a3819570327074508730823031204210329772546054708380738092)) = box36647_15_gram785_run40 := by decide +kernel

private def box36647_15_gram785_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run40.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230))).map Grid.toRows)
private def box36647_15_gram785_run48 : Option (Grid 11) := box36647_15_gram785_run48Rows.map Grid.ofRows
private theorem box36647_15_gram785_run48_eq : (box36647_15_gram785_run40.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230)) = box36647_15_gram785_run48 := by decide +kernel

private def box36647_15_gram785_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run48.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062))).map Grid.toRows)
private def box36647_15_gram785_run56 : Option (Grid 11) := box36647_15_gram785_run56Rows.map Grid.ofRows
private theorem box36647_15_gram785_run56_eq : (box36647_15_gram785_run48.bind (run row36647Orientation.signs 8 0x209792a672549054708380738792a9825062)) = box36647_15_gram785_run56 := by decide +kernel

private def box36647_15_gram785_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram785_run56.bind (run row36647Orientation.signs 1 0x2097))).map Grid.toRows)
private def box36647_15_gram785_run64 : Option (Grid 11) := box36647_15_gram785_run64Rows.map Grid.ofRows
private theorem box36647_15_gram785_run64_eq : (box36647_15_gram785_run56.bind (run row36647Orientation.signs 1 0x2097)) = box36647_15_gram785_run64 := by decide +kernel

private theorem box36647_15_gram785_run : box36647_15_gram784_left.bind (run row36647Orientation.signs 65 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a2654265a165216595648564916481646152) = box36647_15_gram785_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a2654265a165216595648564916481646152 box36647_15_gram785_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a265 box36647_15_gram785_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061 box36647_15_gram785_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a9649864725460547083 box36647_15_gram785_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x209792a672549054708380738792a9825062873232a1a381957032707450873082303120421032977254605470838073809293825062874250614061829032704210 box36647_15_gram785_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x209792a672549054708380738792a9825062873232a1a3819570327074508730823031204210329772546054708380738092 box36647_15_gram785_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230 box36647_15_gram785_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x209792a672549054708380738792a9825062 box36647_15_gram785_run56_eq (box36647_15_gram785_run64_eq))))))))

def box36647_15_gram785 : Tree 11 := .close 65 0x209792a672549054708380738792a9825062873232a1a38195703270745087308230312042103297725460547083807380929382506287425061406182903270421082a980a992a6a96498647254605470837492a06250626052874286a180615061406190416041402182a57495a465a2654265a165216595648564916481646152
private theorem box36647_15_gram785_checked : box36647_15_gram785.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram784_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram785_run (by decide +kernel)

private def box36647_15_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram784_right.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a1652165406595648564816460545062615260525061))).map Grid.toRows)
private def box36647_15_gram786_run0 : Option (Grid 11) := box36647_15_gram786_run0Rows.map Grid.ofRows
private theorem box36647_15_gram786_run0_eq : (box36647_15_gram784_right.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a1652165406595648564816460545062615260525061)) = box36647_15_gram786_run0 := by decide +kernel

private def box36647_15_gram786_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram786_run0.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a16521654065))).map Grid.toRows)
private def box36647_15_gram786_run8 : Option (Grid 11) := box36647_15_gram786_run8Rows.map Grid.ofRows
private theorem box36647_15_gram786_run8_eq : (box36647_15_gram786_run0.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a16521654065)) = box36647_15_gram786_run8 := by decide +kernel

private def box36647_15_gram786_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram786_run8.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a061506140614210))).map Grid.toRows)
private def box36647_15_gram786_run16 : Option (Grid 11) := box36647_15_gram786_run16Rows.map Grid.ofRows
private theorem box36647_15_gram786_run16_eq : (box36647_15_gram786_run8.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a061506140614210)) = box36647_15_gram786_run16 := by decide +kernel

private def box36647_15_gram786_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram786_run16.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a9649864725490546054))).map Grid.toRows)
private def box36647_15_gram786_run24 : Option (Grid 11) := box36647_15_gram786_run24Rows.map Grid.ofRows
private theorem box36647_15_gram786_run24_eq : (box36647_15_gram786_run16.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a9649864725490546054)) = box36647_15_gram786_run24 := by decide +kernel

private def box36647_15_gram786_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram786_run24.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a9))).map Grid.toRows)
private def box36647_15_gram786_run32 : Option (Grid 11) := box36647_15_gram786_run32Rows.map Grid.ofRows
private theorem box36647_15_gram786_run32_eq : (box36647_15_gram786_run24.bind (run row36647Orientation.signs 8 0x21a0a120a0989864905480735062874286a1806182908160421082a9)) = box36647_15_gram786_run32 := by decide +kernel

private def box36647_15_gram786_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram786_run32.bind (run row36647Orientation.signs 6 0x21a0a120a098986490548073))).map Grid.toRows)
private def box36647_15_gram786_run40 : Option (Grid 11) := box36647_15_gram786_run40Rows.map Grid.ofRows
private theorem box36647_15_gram786_run40_eq : (box36647_15_gram786_run32.bind (run row36647Orientation.signs 6 0x21a0a120a098986490548073)) = box36647_15_gram786_run40 := by decide +kernel

private theorem box36647_15_gram786_run : box36647_15_gram784_right.bind (run row36647Orientation.signs 46 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a1652165406595648564816460545062615260525061) = box36647_15_gram786_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a1652165406595648564816460545062615260525061 box36647_15_gram786_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a16521654065 box36647_15_gram786_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a061506140614210 box36647_15_gram786_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a9649864725490546054 box36647_15_gram786_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x21a0a120a0989864905480735062874286a1806182908160421082a9 box36647_15_gram786_run32_eq (box36647_15_gram786_run40_eq)))))

def box36647_15_gram786 : Tree 11 := .close 46 0x21a0a120a0989864905480735062874286a1806182908160421082a980a992a69086a96498647254905460545062a052605286a1a06150614061421082a57495a465a2654265a1652165406595648564816460545062615260525061
private theorem box36647_15_gram786_checked : box36647_15_gram786.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram784_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram786_run (by decide +kernel)

def box36647_15_gram784 : Tree 11 := .split 3 0x604186a46194 5 6 (115145091884018) box36647_15_gram785 box36647_15_gram786
private theorem box36647_15_gram784_checked : box36647_15_gram784.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram778_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram784_run box36647_15_gram784_left_eq box36647_15_gram784_right_eq box36647_15_gram785_checked box36647_15_gram786_checked

def box36647_15_gram778 : Tree 11 := .split 6 0x405242656052425140515041 4 6 (-139702372770378) box36647_15_gram779 box36647_15_gram784
private theorem box36647_15_gram778_checked : box36647_15_gram778.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram777_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram778_run box36647_15_gram778_left_eq box36647_15_gram778_right_eq box36647_15_gram779_checked box36647_15_gram784_checked

private def box36647_15_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram777_right.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a16595649164816461546452615265424251))).map Grid.toRows)
private def box36647_15_gram787_run0 : Option (Grid 11) := box36647_15_gram787_run0Rows.map Grid.ofRows
private theorem box36647_15_gram787_run0_eq : (box36647_15_gram777_right.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a16595649164816461546452615265424251)) = box36647_15_gram787_run0 := by decide +kernel

private def box36647_15_gram787_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram787_run0.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a165))).map Grid.toRows)
private def box36647_15_gram787_run8 : Option (Grid 11) := box36647_15_gram787_run8Rows.map Grid.ofRows
private theorem box36647_15_gram787_run8_eq : (box36647_15_gram787_run0.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a165)) = box36647_15_gram787_run8 := by decide +kernel

private def box36647_15_gram787_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram787_run8.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051))).map Grid.toRows)
private def box36647_15_gram787_run16 : Option (Grid 11) := box36647_15_gram787_run16Rows.map Grid.ofRows
private theorem box36647_15_gram787_run16_eq : (box36647_15_gram787_run8.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051)) = box36647_15_gram787_run16 := by decide +kernel

private def box36647_15_gram787_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram787_run16.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a9649864856492648164))).map Grid.toRows)
private def box36647_15_gram787_run24 : Option (Grid 11) := box36647_15_gram787_run24Rows.map Grid.ofRows
private theorem box36647_15_gram787_run24_eq : (box36647_15_gram787_run16.bind (run row36647Orientation.signs 8 0x8073879280927092904140218290821082a98065a9649864856492648164)) = box36647_15_gram787_run24 := by decide +kernel

private def box36647_15_gram787_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram787_run24.bind (run row36647Orientation.signs 7 0x8073879280927092904140218290))).map Grid.toRows)
private def box36647_15_gram787_run32 : Option (Grid 11) := box36647_15_gram787_run32Rows.map Grid.ofRows
private theorem box36647_15_gram787_run32_eq : (box36647_15_gram787_run24.bind (run row36647Orientation.signs 7 0x8073879280927092904140218290)) = box36647_15_gram787_run32 := by decide +kernel

private theorem box36647_15_gram787_run : box36647_15_gram777_right.bind (run row36647Orientation.signs 39 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a16595649164816461546452615265424251) = box36647_15_gram787_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a16595649164816461546452615265424251 box36647_15_gram787_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a165 box36647_15_gram787_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051 box36647_15_gram787_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x8073879280927092904140218290821082a98065a9649864856492648164 box36647_15_gram787_run24_eq (box36647_15_gram787_run32_eq))))

def box36647_15_gram787 : Tree 11 := .close 39 0x8073879280927092904140218290821082a98065a96498648564926481649254725491549054605286a190514051502121a682a57495a465a2654265a16595649164816461546452615265424251
private theorem box36647_15_gram787_checked : box36647_15_gram787.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram777_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram787_run (by decide +kernel)

def box36647_15_gram777 : Tree 11 := .split 9 0x86a48194615243a8a4652165619491646152 4 5 (16915968338578) box36647_15_gram778 box36647_15_gram787
private theorem box36647_15_gram777_checked : box36647_15_gram777.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram776_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram777_run box36647_15_gram777_left_eq box36647_15_gram777_right_eq box36647_15_gram778_checked box36647_15_gram787_checked

private def box36647_15_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram776_right.bind (run row36647Orientation.signs 6 0x615243a821a6a465a2655062))).map Grid.toRows)
private def box36647_15_gram788_run0 : Option (Grid 11) := box36647_15_gram788_run0Rows.map Grid.ofRows
private theorem box36647_15_gram788_run0_eq : (box36647_15_gram776_right.bind (run row36647Orientation.signs 6 0x615243a821a6a465a2655062)) = box36647_15_gram788_run0 := by decide +kernel

private theorem box36647_15_gram788_run : box36647_15_gram776_right.bind (run row36647Orientation.signs 6 0x615243a821a6a465a2655062) = box36647_15_gram788_run0 :=
  box36647_15_gram788_run0_eq

private def box36647_15_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram788_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram788_left : Option (Grid 11) := box36647_15_gram788_leftRows.map Grid.ofRows
private theorem box36647_15_gram788_left_eq : splitChild? row36647Orientation.signs box36647_15_gram788_run0 0 0 4 5 (16915968338578) false = box36647_15_gram788_left := by decide +kernel

private def box36647_15_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram788_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram788_right : Option (Grid 11) := box36647_15_gram788_rightRows.map Grid.ofRows
private theorem box36647_15_gram788_right_eq : splitChild? row36647Orientation.signs box36647_15_gram788_run0 0 0 4 5 (16915968338578) true = box36647_15_gram788_right := by decide +kernel

private def box36647_15_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram788_left.bind (run row36647Orientation.signs 7 0x4052421082a54265605240515041))).map Grid.toRows)
private def box36647_15_gram789_run0 : Option (Grid 11) := box36647_15_gram789_run0Rows.map Grid.ofRows
private theorem box36647_15_gram789_run0_eq : (box36647_15_gram788_left.bind (run row36647Orientation.signs 7 0x4052421082a54265605240515041)) = box36647_15_gram789_run0 := by decide +kernel

private theorem box36647_15_gram789_run : box36647_15_gram788_left.bind (run row36647Orientation.signs 7 0x4052421082a54265605240515041) = box36647_15_gram789_run0 :=
  box36647_15_gram789_run0_eq

private def box36647_15_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram789_run0 0 0 4 6 (-139702372770378) false).map Grid.toRows)
private def box36647_15_gram789_left : Option (Grid 11) := box36647_15_gram789_leftRows.map Grid.ofRows
private theorem box36647_15_gram789_left_eq : splitChild? row36647Orientation.signs box36647_15_gram789_run0 0 0 4 6 (-139702372770378) false = box36647_15_gram789_left := by decide +kernel

private def box36647_15_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram789_run0 0 0 4 6 (-139702372770378) true).map Grid.toRows)
private def box36647_15_gram789_right : Option (Grid 11) := box36647_15_gram789_rightRows.map Grid.ofRows
private theorem box36647_15_gram789_right_eq : splitChild? row36647Orientation.signs box36647_15_gram789_run0 0 0 4 6 (-139702372770378) true = box36647_15_gram789_right := by decide +kernel

private def box36647_15_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram789_left.bind (run row36647Orientation.signs 7 0x86a48194a4652165619498649164))).map Grid.toRows)
private def box36647_15_gram790_run0 : Option (Grid 11) := box36647_15_gram790_run0Rows.map Grid.ofRows
private theorem box36647_15_gram790_run0_eq : (box36647_15_gram789_left.bind (run row36647Orientation.signs 7 0x86a48194a4652165619498649164)) = box36647_15_gram790_run0 := by decide +kernel

private theorem box36647_15_gram790_run : box36647_15_gram789_left.bind (run row36647Orientation.signs 7 0x86a48194a4652165619498649164) = box36647_15_gram790_run0 :=
  box36647_15_gram790_run0_eq

private def box36647_15_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram790_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram790_left : Option (Grid 11) := box36647_15_gram790_leftRows.map Grid.ofRows
private theorem box36647_15_gram790_left_eq : splitChild? row36647Orientation.signs box36647_15_gram790_run0 0 0 5 6 (139702372770378) false = box36647_15_gram790_left := by decide +kernel

private def box36647_15_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram790_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram790_right : Option (Grid 11) := box36647_15_gram790_rightRows.map Grid.ofRows
private theorem box36647_15_gram790_right_eq : splitChild? row36647Orientation.signs box36647_15_gram790_run0 0 0 5 6 (139702372770378) true = box36647_15_gram790_right := by decide +kernel

private def box36647_15_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram790_left.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a964806140617495a465a26542659564916481646152))).map Grid.toRows)
private def box36647_15_gram791_run0 : Option (Grid 11) := box36647_15_gram791_run0Rows.map Grid.ofRows
private theorem box36647_15_gram791_run0_eq : (box36647_15_gram790_left.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a964806140617495a465a26542659564916481646152)) = box36647_15_gram791_run0 := by decide +kernel

private def box36647_15_gram791_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram791_run0.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a96480614061))).map Grid.toRows)
private def box36647_15_gram791_run8 : Option (Grid 11) := box36647_15_gram791_run8Rows.map Grid.ofRows
private theorem box36647_15_gram791_run8_eq : (box36647_15_gram791_run0.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a96480614061)) = box36647_15_gram791_run8 := by decide +kernel

private def box36647_15_gram791_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram791_run8.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a06598648164925460525042))).map Grid.toRows)
private def box36647_15_gram791_run16 : Option (Grid 11) := box36647_15_gram791_run16Rows.map Grid.ofRows
private theorem box36647_15_gram791_run16_eq : (box36647_15_gram791_run8.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a06598648164925460525042)) = box36647_15_gram791_run16 := by decide +kernel

private def box36647_15_gram791_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram791_run16.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a9))).map Grid.toRows)
private def box36647_15_gram791_run24 : Option (Grid 11) := box36647_15_gram791_run24Rows.map Grid.ofRows
private theorem box36647_15_gram791_run24_eq : (box36647_15_gram791_run16.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a9)) = box36647_15_gram791_run24 := by decide +kernel

private def box36647_15_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram791_run24.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270))).map Grid.toRows)
private def box36647_15_gram791_run32 : Option (Grid 11) := box36647_15_gram791_run32Rows.map Grid.ofRows
private theorem box36647_15_gram791_run32_eq : (box36647_15_gram791_run24.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270)) = box36647_15_gram791_run32 := by decide +kernel

private def box36647_15_gram791_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram791_run32.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a285428230325443823270431042105397))).map Grid.toRows)
private def box36647_15_gram791_run40 : Option (Grid 11) := box36647_15_gram791_run40Rows.map Grid.ofRows
private theorem box36647_15_gram791_run40_eq : (box36647_15_gram791_run32.bind (run row36647Orientation.signs 8 0xa28686a58564865486a285a285428230325443823270431042105397)) = box36647_15_gram791_run40 := by decide +kernel

private def box36647_15_gram791_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram791_run40.bind (run row36647Orientation.signs 6 0xa28686a58564865486a285a2))).map Grid.toRows)
private def box36647_15_gram791_run48 : Option (Grid 11) := box36647_15_gram791_run48Rows.map Grid.ofRows
private theorem box36647_15_gram791_run48_eq : (box36647_15_gram791_run40.bind (run row36647Orientation.signs 6 0xa28686a58564865486a285a2)) = box36647_15_gram791_run48 := by decide +kernel

private theorem box36647_15_gram791_run : box36647_15_gram790_left.bind (run row36647Orientation.signs 54 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a964806140617495a465a26542659564916481646152) = box36647_15_gram791_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a964806140617495a465a26542659564916481646152 box36647_15_gram791_run0_eq (run_from_eq row36647Orientation.signs 8 38 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a96480614061 box36647_15_gram791_run8_eq (run_from_eq row36647Orientation.signs 8 30 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a06598648164925460525042 box36647_15_gram791_run16_eq (run_from_eq row36647Orientation.signs 8 22 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a9 box36647_15_gram791_run24_eq (run_from_eq row36647Orientation.signs 8 14 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270 box36647_15_gram791_run32_eq (run_from_eq row36647Orientation.signs 8 6 0xa28686a58564865486a285a285428230325443823270431042105397 box36647_15_gram791_run40_eq (box36647_15_gram791_run48_eq))))))

def box36647_15_gram791 : Tree 11 := .close 54 0xa28686a58564865486a285a28542823032544382327043104210539732747083938243828742406182903270821070836052874250618160821082a980a9a098a0659864816492546052504250619041421086a4a084a964806140617495a465a26542659564916481646152
private theorem box36647_15_gram791_checked : box36647_15_gram791.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram790_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram791_run (by decide +kernel)

private def box36647_15_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram790_right.bind (run row36647Orientation.signs 8 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a9649164615280614061a465a26542652165956461526052))).map Grid.toRows)
private def box36647_15_gram792_run0 : Option (Grid 11) := box36647_15_gram792_run0Rows.map Grid.ofRows
private theorem box36647_15_gram792_run0_eq : (box36647_15_gram790_right.bind (run row36647Orientation.signs 8 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a9649164615280614061a465a26542652165956461526052)) = box36647_15_gram792_run0 := by decide +kernel

private def box36647_15_gram792_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram792_run0.bind (run row36647Orientation.signs 8 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a964916461528061))).map Grid.toRows)
private def box36647_15_gram792_run8 : Option (Grid 11) := box36647_15_gram792_run8Rows.map Grid.ofRows
private theorem box36647_15_gram792_run8_eq : (box36647_15_gram792_run0.bind (run row36647Orientation.signs 8 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a964916461528061)) = box36647_15_gram792_run8 := by decide +kernel

private def box36647_15_gram792_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram792_run8.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065986490546054504290415041))).map Grid.toRows)
private def box36647_15_gram792_run16 : Option (Grid 11) := box36647_15_gram792_run16Rows.map Grid.ofRows
private theorem box36647_15_gram792_run16_eq : (box36647_15_gram792_run8.bind (run row36647Orientation.signs 8 0x425121a0a0988096a065986490546054504290415041)) = box36647_15_gram792_run16 := by decide +kernel

private def box36647_15_gram792_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram792_run16.bind (run row36647Orientation.signs 3 0x425121a0a098))).map Grid.toRows)
private def box36647_15_gram792_run24 : Option (Grid 11) := box36647_15_gram792_run24Rows.map Grid.ofRows
private theorem box36647_15_gram792_run24_eq : (box36647_15_gram792_run16.bind (run row36647Orientation.signs 3 0x425121a0a098)) = box36647_15_gram792_run24 := by decide +kernel

private theorem box36647_15_gram792_run : box36647_15_gram790_right.bind (run row36647Orientation.signs 27 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a9649164615280614061a465a26542652165956461526052) = box36647_15_gram792_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a9649164615280614061a465a26542652165956461526052 box36647_15_gram792_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a964916461528061 box36647_15_gram792_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x425121a0a0988096a065986490546054504290415041 box36647_15_gram792_run16_eq (box36647_15_gram792_run24_eq)))

def box36647_15_gram792 : Tree 11 := .close 27 0x425121a0a0988096a0659864905460545042904150414210a16586a4a084a9649164615280614061a465a26542652165956461526052
private theorem box36647_15_gram792_checked : box36647_15_gram792.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram790_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram792_run (by decide +kernel)

def box36647_15_gram790 : Tree 11 := .split 7 0x86a48194a4652165619498649164 5 6 (139702372770378) box36647_15_gram791 box36647_15_gram792
private theorem box36647_15_gram790_checked : box36647_15_gram790.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram789_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram790_run box36647_15_gram790_left_eq box36647_15_gram790_right_eq box36647_15_gram791_checked box36647_15_gram792_checked

private def box36647_15_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram789_right.bind (run row36647Orientation.signs 8 0x406186a46152a0616041a4652165619495649164))).map Grid.toRows)
private def box36647_15_gram793_run0 : Option (Grid 11) := box36647_15_gram793_run0Rows.map Grid.ofRows
private theorem box36647_15_gram793_run0_eq : (box36647_15_gram789_right.bind (run row36647Orientation.signs 8 0x406186a46152a0616041a4652165619495649164)) = box36647_15_gram793_run0 := by decide +kernel

private def box36647_15_gram793_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram793_run0.bind (run row36647Orientation.signs 2 0x406186a4))).map Grid.toRows)
private def box36647_15_gram793_run8 : Option (Grid 11) := box36647_15_gram793_run8Rows.map Grid.ofRows
private theorem box36647_15_gram793_run8_eq : (box36647_15_gram793_run0.bind (run row36647Orientation.signs 2 0x406186a4)) = box36647_15_gram793_run8 := by decide +kernel

private theorem box36647_15_gram793_run : box36647_15_gram789_right.bind (run row36647Orientation.signs 10 0x406186a46152a0616041a4652165619495649164) = box36647_15_gram793_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x406186a46152a0616041a4652165619495649164 box36647_15_gram793_run0_eq (box36647_15_gram793_run8_eq)

private def box36647_15_gram793_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram793_run8 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram793_left : Option (Grid 11) := box36647_15_gram793_leftRows.map Grid.ofRows
private theorem box36647_15_gram793_left_eq : splitChild? row36647Orientation.signs box36647_15_gram793_run8 0 0 5 6 (139702372770378) false = box36647_15_gram793_left := by decide +kernel

private def box36647_15_gram793_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram793_run8 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram793_right : Option (Grid 11) := box36647_15_gram793_rightRows.map Grid.ofRows
private theorem box36647_15_gram793_right_eq : splitChild? row36647Orientation.signs box36647_15_gram793_run8 0 0 5 6 (139702372770378) true = box36647_15_gram793_right := by decide +kernel

private def box36647_15_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram793_left.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265a1652165619495648164645261524210))).map Grid.toRows)
private def box36647_15_gram794_run0 : Option (Grid 11) := box36647_15_gram794_run0Rows.map Grid.ofRows
private theorem box36647_15_gram794_run0_eq : (box36647_15_gram793_left.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265a1652165619495648164645261524210)) = box36647_15_gram794_run0 := by decide +kernel

private def box36647_15_gram794_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram794_run0.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265))).map Grid.toRows)
private def box36647_15_gram794_run8 : Option (Grid 11) := box36647_15_gram794_run8Rows.map Grid.ofRows
private theorem box36647_15_gram794_run8_eq : (box36647_15_gram794_run0.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265)) = box36647_15_gram794_run8 := by decide +kernel

private def box36647_15_gram794_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram794_run8.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062))).map Grid.toRows)
private def box36647_15_gram794_run16 : Option (Grid 11) := box36647_15_gram794_run16Rows.map Grid.ofRows
private theorem box36647_15_gram794_run16_eq : (box36647_15_gram794_run8.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062)) = box36647_15_gram794_run16 := by decide +kernel

private def box36647_15_gram794_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram794_run16.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a68096))).map Grid.toRows)
private def box36647_15_gram794_run24 : Option (Grid 11) := box36647_15_gram794_run24Rows.map Grid.ofRows
private theorem box36647_15_gram794_run24_eq : (box36647_15_gram794_run16.bind (run row36647Orientation.signs 8 0xa980a920a21080a990a8a09892a68096)) = box36647_15_gram794_run24 := by decide +kernel

private theorem box36647_15_gram794_run : box36647_15_gram793_left.bind (run row36647Orientation.signs 32 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265a1652165619495648164645261524210) = box36647_15_gram794_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265a1652165619495648164645261524210 box36647_15_gram794_run0_eq (run_from_eq row36647Orientation.signs 8 16 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265 box36647_15_gram794_run8_eq (run_from_eq row36647Orientation.signs 8 8 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062 box36647_15_gram794_run16_eq (box36647_15_gram794_run24_eq)))

def box36647_15_gram794 : Tree 11 := .close 32 0xa980a920a21080a990a8a09892a680969086a065a964986492549054a0625062605286a1506140616041a465a2654265a1652165619495648164645261524210
private theorem box36647_15_gram794_checked : box36647_15_gram794.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram793_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram794_run (by decide +kernel)

private def box36647_15_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram793_right.bind (run row36647Orientation.signs 8 0x21a02140a0988096a2654265a165406586a46194a96498649054a0625062645260525061904160414210))).map Grid.toRows)
private def box36647_15_gram795_run0 : Option (Grid 11) := box36647_15_gram795_run0Rows.map Grid.ofRows
private theorem box36647_15_gram795_run0_eq : (box36647_15_gram793_right.bind (run row36647Orientation.signs 8 0x21a02140a0988096a2654265a165406586a46194a96498649054a0625062645260525061904160414210)) = box36647_15_gram795_run0 := by decide +kernel

private def box36647_15_gram795_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram795_run0.bind (run row36647Orientation.signs 8 0x21a02140a0988096a2654265a165406586a46194a96498649054))).map Grid.toRows)
private def box36647_15_gram795_run8 : Option (Grid 11) := box36647_15_gram795_run8Rows.map Grid.ofRows
private theorem box36647_15_gram795_run8_eq : (box36647_15_gram795_run0.bind (run row36647Orientation.signs 8 0x21a02140a0988096a2654265a165406586a46194a96498649054)) = box36647_15_gram795_run8 := by decide +kernel

private def box36647_15_gram795_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram795_run8.bind (run row36647Orientation.signs 5 0x21a02140a0988096a265))).map Grid.toRows)
private def box36647_15_gram795_run16 : Option (Grid 11) := box36647_15_gram795_run16Rows.map Grid.ofRows
private theorem box36647_15_gram795_run16_eq : (box36647_15_gram795_run8.bind (run row36647Orientation.signs 5 0x21a02140a0988096a265)) = box36647_15_gram795_run16 := by decide +kernel

private theorem box36647_15_gram795_run : box36647_15_gram793_right.bind (run row36647Orientation.signs 21 0x21a02140a0988096a2654265a165406586a46194a96498649054a0625062645260525061904160414210) = box36647_15_gram795_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x21a02140a0988096a2654265a165406586a46194a96498649054a0625062645260525061904160414210 box36647_15_gram795_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x21a02140a0988096a2654265a165406586a46194a96498649054 box36647_15_gram795_run8_eq (box36647_15_gram795_run16_eq))

def box36647_15_gram795 : Tree 11 := .close 21 0x21a02140a0988096a2654265a165406586a46194a96498649054a0625062645260525061904160414210
private theorem box36647_15_gram795_checked : box36647_15_gram795.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram793_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram795_run (by decide +kernel)

def box36647_15_gram793 : Tree 11 := .split 10 0x406186a46152a0616041a4652165619495649164 5 6 (139702372770378) box36647_15_gram794 box36647_15_gram795
private theorem box36647_15_gram793_checked : box36647_15_gram793.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram789_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram793_run box36647_15_gram793_left_eq box36647_15_gram793_right_eq box36647_15_gram794_checked box36647_15_gram795_checked

def box36647_15_gram789 : Tree 11 := .split 7 0x4052421082a54265605240515041 4 6 (-139702372770378) box36647_15_gram790 box36647_15_gram793
private theorem box36647_15_gram789_checked : box36647_15_gram789.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram788_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram789_run box36647_15_gram789_left_eq box36647_15_gram789_right_eq box36647_15_gram790_checked box36647_15_gram793_checked

private def box36647_15_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram788_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_15_gram796_run0 : Option (Grid 11) := box36647_15_gram796_run0Rows.map Grid.ofRows
private theorem box36647_15_gram796_run0_eq : (box36647_15_gram788_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_15_gram796_run0 := by decide +kernel

private theorem box36647_15_gram796_run : box36647_15_gram788_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_15_gram796_run0 :=
  box36647_15_gram796_run0_eq

def box36647_15_gram796 : Tree 11 := .close 2 0x65424251
private theorem box36647_15_gram796_checked : box36647_15_gram796.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram788_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram796_run (by decide +kernel)

def box36647_15_gram788 : Tree 11 := .split 6 0x615243a821a6a465a2655062 4 5 (16915968338578) box36647_15_gram789 box36647_15_gram796
private theorem box36647_15_gram788_checked : box36647_15_gram788.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram776_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram788_run box36647_15_gram788_left_eq box36647_15_gram788_right_eq box36647_15_gram789_checked box36647_15_gram796_checked

def box36647_15_gram776 : Tree 11 := .split 2 0x21a66194 5 6 (127423732327198) box36647_15_gram777 box36647_15_gram788
private theorem box36647_15_gram776_checked : box36647_15_gram776.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram775_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram776_run box36647_15_gram776_left_eq box36647_15_gram776_right_eq box36647_15_gram777_checked box36647_15_gram788_checked

private def box36647_15_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram775_right.bind (run row36647Orientation.signs 6 0x21a661949164615221a66194))).map Grid.toRows)
private def box36647_15_gram797_run0 : Option (Grid 11) := box36647_15_gram797_run0Rows.map Grid.ofRows
private theorem box36647_15_gram797_run0_eq : (box36647_15_gram775_right.bind (run row36647Orientation.signs 6 0x21a661949164615221a66194)) = box36647_15_gram797_run0 := by decide +kernel

private theorem box36647_15_gram797_run : box36647_15_gram775_right.bind (run row36647Orientation.signs 6 0x21a661949164615221a66194) = box36647_15_gram797_run0 :=
  box36647_15_gram797_run0_eq

private def box36647_15_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram797_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram797_left : Option (Grid 11) := box36647_15_gram797_leftRows.map Grid.ofRows
private theorem box36647_15_gram797_left_eq : splitChild? row36647Orientation.signs box36647_15_gram797_run0 0 0 5 6 (127423732327198) false = box36647_15_gram797_left := by decide +kernel

private def box36647_15_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram797_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram797_right : Option (Grid 11) := box36647_15_gram797_rightRows.map Grid.ofRows
private theorem box36647_15_gram797_right_eq : splitChild? row36647Orientation.signs box36647_15_gram797_run0 0 0 5 6 (127423732327198) true = box36647_15_gram797_right := by decide +kernel

private def box36647_15_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram797_left.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051502143a886a5a4654265216581948564))).map Grid.toRows)
private def box36647_15_gram798_run0 : Option (Grid 11) := box36647_15_gram798_run0Rows.map Grid.ofRows
private theorem box36647_15_gram798_run0_eq : (box36647_15_gram797_left.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051502143a886a5a4654265216581948564)) = box36647_15_gram798_run0 := by decide +kernel

private def box36647_15_gram798_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run0.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051))).map Grid.toRows)
private def box36647_15_gram798_run8 : Option (Grid 11) := box36647_15_gram798_run8Rows.map Grid.ofRows
private theorem box36647_15_gram798_run8_eq : (box36647_15_gram798_run0.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051)) = box36647_15_gram798_run8 := by decide +kernel

private def box36647_15_gram798_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run8.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a1506140616041))).map Grid.toRows)
private def box36647_15_gram798_run16 : Option (Grid 11) := box36647_15_gram798_run16Rows.map Grid.ofRows
private theorem box36647_15_gram798_run16_eq : (box36647_15_gram798_run8.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a1506140616041)) = box36647_15_gram798_run16 := by decide +kernel

private def box36647_15_gram798_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run16.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542))).map Grid.toRows)
private def box36647_15_gram798_run24 : Option (Grid 11) := box36647_15_gram798_run24Rows.map Grid.ofRows
private theorem box36647_15_gram798_run24_eq : (box36647_15_gram798_run16.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542)) = box36647_15_gram798_run24 := by decide +kernel

private def box36647_15_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run24.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140))).map Grid.toRows)
private def box36647_15_gram798_run32 : Option (Grid 11) := box36647_15_gram798_run32Rows.map Grid.ofRows
private theorem box36647_15_gram798_run32_eq : (box36647_15_gram798_run24.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140)) = box36647_15_gram798_run32 := by decide +kernel

private def box36647_15_gram798_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run32.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a1656152))).map Grid.toRows)
private def box36647_15_gram798_run40 : Option (Grid 11) := box36647_15_gram798_run40Rows.map Grid.ofRows
private theorem box36647_15_gram798_run40_eq : (box36647_15_gram798_run32.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a1656152)) = box36647_15_gram798_run40 := by decide +kernel

private def box36647_15_gram798_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run40.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a36150614061))).map Grid.toRows)
private def box36647_15_gram798_run48 : Option (Grid 11) := box36647_15_gram798_run48Rows.map Grid.ofRows
private theorem box36647_15_gram798_run48_eq : (box36647_15_gram798_run40.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a36150614061)) = box36647_15_gram798_run48 := by decide +kernel

private def box36647_15_gram798_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run48.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a2546264526152))).map Grid.toRows)
private def box36647_15_gram798_run56 : Option (Grid 11) := box36647_15_gram798_run56Rows.map Grid.ofRows
private theorem box36647_15_gram798_run56_eq : (box36647_15_gram798_run48.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a2546264526152)) = box36647_15_gram798_run56 := by decide +kernel

private def box36647_15_gram798_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run56.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194))).map Grid.toRows)
private def box36647_15_gram798_run64 : Option (Grid 11) := box36647_15_gram798_run64Rows.map Grid.ofRows
private theorem box36647_15_gram798_run64_eq : (box36647_15_gram798_run56.bind (run row36647Orientation.signs 8 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194)) = box36647_15_gram798_run64 := by decide +kernel

private def box36647_15_gram798_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run64.bind (run row36647Orientation.signs 8 0x907550749564905470838073879274925462506264526542604280614061))).map Grid.toRows)
private def box36647_15_gram798_run72 : Option (Grid 11) := box36647_15_gram798_run72Rows.map Grid.ofRows
private theorem box36647_15_gram798_run72_eq : (box36647_15_gram798_run64.bind (run row36647Orientation.signs 8 0x907550749564905470838073879274925462506264526542604280614061)) = box36647_15_gram798_run72 := by decide +kernel

private def box36647_15_gram798_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram798_run72.bind (run row36647Orientation.signs 7 0x9075507495649054708380738792))).map Grid.toRows)
private def box36647_15_gram798_run80 : Option (Grid 11) := box36647_15_gram798_run80Rows.map Grid.ofRows
private theorem box36647_15_gram798_run80_eq : (box36647_15_gram798_run72.bind (run row36647Orientation.signs 7 0x9075507495649054708380738792)) = box36647_15_gram798_run80 := by decide +kernel

private theorem box36647_15_gram798_run : box36647_15_gram797_left.bind (run row36647Orientation.signs 87 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051502143a886a5a4654265216581948564) = box36647_15_gram798_run80 :=
  run_from_eq row36647Orientation.signs 8 79 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051502143a886a5a4654265216581948564 box36647_15_gram798_run0_eq (run_from_eq row36647Orientation.signs 8 71 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051 box36647_15_gram798_run8_eq (run_from_eq row36647Orientation.signs 8 63 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a1506140616041 box36647_15_gram798_run16_eq (run_from_eq row36647Orientation.signs 8 55 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542 box36647_15_gram798_run24_eq (run_from_eq row36647Orientation.signs 8 47 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140 box36647_15_gram798_run32_eq (run_from_eq row36647Orientation.signs 8 39 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a1656152 box36647_15_gram798_run40_eq (run_from_eq row36647Orientation.signs 8 31 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a36150614061 box36647_15_gram798_run48_eq (run_from_eq row36647Orientation.signs 8 23 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a2546264526152 box36647_15_gram798_run56_eq (run_from_eq row36647Orientation.signs 8 15 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194 box36647_15_gram798_run64_eq (run_from_eq row36647Orientation.signs 8 7 0x907550749564905470838073879274925462506264526542604280614061 box36647_15_gram798_run72_eq (box36647_15_gram798_run80_eq))))))))))

def box36647_15_gram798 : Tree 11 := .close 87 0x90755074956490547083807387927492546250626452654260428061406182304210321082a54265216580656194986495648564926431a25462645261526052654286a132a1a381a3615061406131606320421092a6a2654265a165615260526542638150614061604132703140431042106194a9648164645261526542406142106384605286a150614061604140657062605250616041816461524051502143a886a5a4654265216581948564
private theorem box36647_15_gram798_checked : box36647_15_gram798.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram797_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram798_run (by decide +kernel)

private def box36647_15_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram797_right.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a4615260525061a46521658194956450626152))).map Grid.toRows)
private def box36647_15_gram799_run0 : Option (Grid 11) := box36647_15_gram799_run0Rows.map Grid.ofRows
private theorem box36647_15_gram799_run0_eq : (box36647_15_gram797_right.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a4615260525061a46521658194956450626152)) = box36647_15_gram799_run0 := by decide +kernel

private def box36647_15_gram799_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram799_run0.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a46152))).map Grid.toRows)
private def box36647_15_gram799_run8 : Option (Grid 11) := box36647_15_gram799_run8Rows.map Grid.ofRows
private theorem box36647_15_gram799_run8_eq : (box36647_15_gram799_run0.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a46152)) = box36647_15_gram799_run8 := by decide +kernel

private def box36647_15_gram799_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram799_run8.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a1806150614061604142104065))).map Grid.toRows)
private def box36647_15_gram799_run16 : Option (Grid 11) := box36647_15_gram799_run16Rows.map Grid.ofRows
private theorem box36647_15_gram799_run16_eq : (box36647_15_gram799_run8.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a1806150614061604142104065)) = box36647_15_gram799_run16 := by decide +kernel

private def box36647_15_gram799_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram799_run16.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052))).map Grid.toRows)
private def box36647_15_gram799_run24 : Option (Grid 11) := box36647_15_gram799_run24Rows.map Grid.ofRows
private theorem box36647_15_gram799_run24_eq : (box36647_15_gram799_run16.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052)) = box36647_15_gram799_run24 := by decide +kernel

private def box36647_15_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram799_run24.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a96498648564))).map Grid.toRows)
private def box36647_15_gram799_run32 : Option (Grid 11) := box36647_15_gram799_run32Rows.map Grid.ofRows
private theorem box36647_15_gram799_run32_eq : (box36647_15_gram799_run24.bind (run row36647Orientation.signs 8 0xa120a0988096908686a5a265a1652165a0656194a084a96498648564)) = box36647_15_gram799_run32 := by decide +kernel

private def box36647_15_gram799_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram799_run32.bind (run row36647Orientation.signs 6 0xa120a0988096908686a5a265))).map Grid.toRows)
private def box36647_15_gram799_run40 : Option (Grid 11) := box36647_15_gram799_run40Rows.map Grid.ofRows
private theorem box36647_15_gram799_run40_eq : (box36647_15_gram799_run32.bind (run row36647Orientation.signs 6 0xa120a0988096908686a5a265)) = box36647_15_gram799_run40 := by decide +kernel

private theorem box36647_15_gram799_run : box36647_15_gram797_right.bind (run row36647Orientation.signs 46 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a4615260525061a46521658194956450626152) = box36647_15_gram799_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a4615260525061a46521658194956450626152 box36647_15_gram799_run0_eq (run_from_eq row36647Orientation.signs 8 30 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a46152 box36647_15_gram799_run8_eq (run_from_eq row36647Orientation.signs 8 22 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a1806150614061604142104065 box36647_15_gram799_run16_eq (run_from_eq row36647Orientation.signs 8 14 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052 box36647_15_gram799_run24_eq (run_from_eq row36647Orientation.signs 8 6 0xa120a0988096908686a5a265a1652165a0656194a084a96498648564 box36647_15_gram799_run32_eq (box36647_15_gram799_run40_eq)))))

def box36647_15_gram799 : Tree 11 := .close 46 0xa120a0988096908686a5a265a1652165a0656194a084a9649864856490645064905460545462645261526052654286a180615061406160414210406581645062605250616041406586a4615260525061a46521658194956450626152
private theorem box36647_15_gram799_checked : box36647_15_gram799.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram797_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram799_run (by decide +kernel)

def box36647_15_gram797 : Tree 11 := .split 6 0x21a661949164615221a66194 5 6 (127423732327198) box36647_15_gram798 box36647_15_gram799
private theorem box36647_15_gram797_checked : box36647_15_gram797.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram775_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram797_run box36647_15_gram797_left_eq box36647_15_gram797_right_eq box36647_15_gram798_checked box36647_15_gram799_checked

def box36647_15_gram775 : Tree 11 := .split 4 0x6152215442659154 4 6 (-127423732327198) box36647_15_gram776 box36647_15_gram797
private theorem box36647_15_gram775_checked : box36647_15_gram775.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram774_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram775_run box36647_15_gram775_left_eq box36647_15_gram775_right_eq box36647_15_gram776_checked box36647_15_gram797_checked

private def box36647_15_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram774_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram800_run0 : Option (Grid 11) := box36647_15_gram800_run0Rows.map Grid.ofRows
private theorem box36647_15_gram800_run0_eq : (box36647_15_gram774_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram800_run0 := by decide +kernel

private theorem box36647_15_gram800_run : box36647_15_gram774_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram800_run0 :=
  box36647_15_gram800_run0_eq

private def box36647_15_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram800_run0 0 0 4 6 (-127423732327198) false).map Grid.toRows)
private def box36647_15_gram800_left : Option (Grid 11) := box36647_15_gram800_leftRows.map Grid.ofRows
private theorem box36647_15_gram800_left_eq : splitChild? row36647Orientation.signs box36647_15_gram800_run0 0 0 4 6 (-127423732327198) false = box36647_15_gram800_left := by decide +kernel

private def box36647_15_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram800_run0 0 0 4 6 (-127423732327198) true).map Grid.toRows)
private def box36647_15_gram800_right : Option (Grid 11) := box36647_15_gram800_rightRows.map Grid.ofRows
private theorem box36647_15_gram800_right_eq : splitChild? row36647Orientation.signs box36647_15_gram800_run0 0 0 4 6 (-127423732327198) true = box36647_15_gram800_right := by decide +kernel

private def box36647_15_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram800_left.bind (run row36647Orientation.signs 8 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a6615221a6215442656194915442a695646154))).map Grid.toRows)
private def box36647_15_gram801_run0 : Option (Grid 11) := box36647_15_gram801_run0Rows.map Grid.ofRows
private theorem box36647_15_gram801_run0_eq : (box36647_15_gram800_left.bind (run row36647Orientation.signs 8 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a6615221a6215442656194915442a695646154)) = box36647_15_gram801_run0 := by decide +kernel

private def box36647_15_gram801_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram801_run0.bind (run row36647Orientation.signs 8 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a66152))).map Grid.toRows)
private def box36647_15_gram801_run8 : Option (Grid 11) := box36647_15_gram801_run8Rows.map Grid.ofRows
private theorem box36647_15_gram801_run8_eq : (box36647_15_gram801_run0.bind (run row36647Orientation.signs 8 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a66152)) = box36647_15_gram801_run8 := by decide +kernel

private def box36647_15_gram801_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram801_run8.bind (run row36647Orientation.signs 8 0x654242515462425121a661949154956464526152425121a661949154956464524251))).map Grid.toRows)
private def box36647_15_gram801_run16 : Option (Grid 11) := box36647_15_gram801_run16Rows.map Grid.ofRows
private theorem box36647_15_gram801_run16_eq : (box36647_15_gram801_run8.bind (run row36647Orientation.signs 8 0x654242515462425121a661949154956464526152425121a661949154956464524251)) = box36647_15_gram801_run16 := by decide +kernel

private def box36647_15_gram801_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram801_run16.bind (run row36647Orientation.signs 8 0x654242515462425121a66194915495646452))).map Grid.toRows)
private def box36647_15_gram801_run24 : Option (Grid 11) := box36647_15_gram801_run24Rows.map Grid.ofRows
private theorem box36647_15_gram801_run24_eq : (box36647_15_gram801_run16.bind (run row36647Orientation.signs 8 0x654242515462425121a66194915495646452)) = box36647_15_gram801_run24 := by decide +kernel

private def box36647_15_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram801_run24.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_15_gram801_run32 : Option (Grid 11) := box36647_15_gram801_run32Rows.map Grid.ofRows
private theorem box36647_15_gram801_run32_eq : (box36647_15_gram801_run24.bind (run row36647Orientation.signs 1 0x6542)) = box36647_15_gram801_run32 := by decide +kernel

private theorem box36647_15_gram801_run : box36647_15_gram800_left.bind (run row36647Orientation.signs 33 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a6615221a6215442656194915442a695646154) = box36647_15_gram801_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a6615221a6215442656194915442a695646154 box36647_15_gram801_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a66152 box36647_15_gram801_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x654242515462425121a661949154956464526152425121a661949154956464524251 box36647_15_gram801_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x654242515462425121a66194915495646452 box36647_15_gram801_run24_eq (box36647_15_gram801_run32_eq))))

def box36647_15_gram801 : Tree 11 := .close 33 0x654242515462425121a661949154956464526152425121a66194915495646452425121a66194915495646452425121a6615221a6215442656194915442a695646154
private theorem box36647_15_gram801_checked : box36647_15_gram801.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram800_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram801_run (by decide +kernel)

private def box36647_15_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram800_right.bind (run row36647Orientation.signs 5 0x654242512154426542a6))).map Grid.toRows)
private def box36647_15_gram802_run0 : Option (Grid 11) := box36647_15_gram802_run0Rows.map Grid.ofRows
private theorem box36647_15_gram802_run0_eq : (box36647_15_gram800_right.bind (run row36647Orientation.signs 5 0x654242512154426542a6)) = box36647_15_gram802_run0 := by decide +kernel

private theorem box36647_15_gram802_run : box36647_15_gram800_right.bind (run row36647Orientation.signs 5 0x654242512154426542a6) = box36647_15_gram802_run0 :=
  box36647_15_gram802_run0_eq

def box36647_15_gram802 : Tree 11 := .close 5 0x654242512154426542a6
private theorem box36647_15_gram802_checked : box36647_15_gram802.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram800_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram802_run (by decide +kernel)

def box36647_15_gram800 : Tree 11 := .split 1 0x4251 4 6 (-127423732327198) box36647_15_gram801 box36647_15_gram802
private theorem box36647_15_gram800_checked : box36647_15_gram800.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram774_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram800_run box36647_15_gram800_left_eq box36647_15_gram800_right_eq box36647_15_gram801_checked box36647_15_gram802_checked

def box36647_15_gram774 : Tree 11 := .split 2 0x42a6a265 4 5 (29194608781758) box36647_15_gram775 box36647_15_gram800
theorem box36647_15_gram774_checked : box36647_15_gram774.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram773_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram774_run box36647_15_gram774_left_eq box36647_15_gram774_right_eq box36647_15_gram775_checked box36647_15_gram800_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
