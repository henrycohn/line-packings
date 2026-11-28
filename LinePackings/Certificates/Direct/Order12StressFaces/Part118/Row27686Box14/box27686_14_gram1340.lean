module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram1340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1304_right.bind (run row27686Orientation.signs 11 0x321082732130321021303210a2732130a37132718731))).map Grid.toRows)
private def box27686_14_gram1340_run0 : Option (Grid 12) := box27686_14_gram1340_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1340_run0_eq : (box27686_14_gram1304_right.bind (run row27686Orientation.signs 11 0x321082732130321021303210a2732130a37132718731)) = box27686_14_gram1340_run0 := by decide +kernel

private theorem box27686_14_gram1340_run : box27686_14_gram1304_right.bind (run row27686Orientation.signs 11 0x321082732130321021303210a2732130a37132718731) = box27686_14_gram1340_run0 :=
  box27686_14_gram1340_run0_eq

private def box27686_14_gram1340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1340_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram1340_left : Option (Grid 12) := box27686_14_gram1340_leftRows.map Grid.ofRows
private theorem box27686_14_gram1340_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1340_run0 0 0 1 10 (90676120585678) false = box27686_14_gram1340_left := by decide +kernel

private def box27686_14_gram1340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1340_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram1340_right : Option (Grid 12) := box27686_14_gram1340_rightRows.map Grid.ofRows
private theorem box27686_14_gram1340_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1340_run0 0 0 1 10 (90676120585678) true = box27686_14_gram1340_right := by decide +kernel

private def box27686_14_gram1341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1340_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087807391439043b072a07287a1b78173814371a2718271983197318731703198309174b78397837183b08370838173807387a1))).map Grid.toRows)
private def box27686_14_gram1341_run0 : Option (Grid 12) := box27686_14_gram1341_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1341_run0_eq : (box27686_14_gram1340_left.bind (run row27686Orientation.signs 32 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087807391439043b072a07287a1b78173814371a2718271983197318731703198309174b78397837183b08370838173807387a1)) = box27686_14_gram1341_run0 := by decide +kernel

private def box27686_14_gram1341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1341_run0.bind (run row27686Orientation.signs 8 0x97b2b781b2818271973192a0a9809280))).map Grid.toRows)
private def box27686_14_gram1341_run32 : Option (Grid 12) := box27686_14_gram1341_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1341_run32_eq : (box27686_14_gram1341_run0.bind (run row27686Orientation.signs 8 0x97b2b781b2818271973192a0a9809280)) = box27686_14_gram1341_run32 := by decide +kernel

private theorem box27686_14_gram1341_run : box27686_14_gram1340_left.bind (run row27686Orientation.signs 40 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087807391439043b072a07287a1b78173814371a2718271983197318731703198309174b78397837183b08370838173807387a1) = box27686_14_gram1341_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087807391439043b072a07287a1b78173814371a2718271983197318731703198309174b78397837183b08370838173807387a1 box27686_14_gram1341_run0_eq (box27686_14_gram1341_run32_eq)

def box27686_14_gram1341 : Tree 12 := .close 40 0x97b2b781b2818271973192a0a9809280b1802180b09882a781a7b197a087807391439043b072a07287a1b78173814371a2718271983197318731703198309174b78397837183b08370838173807387a1
private theorem box27686_14_gram1341_checked : box27686_14_gram1341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1340_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1341_run (by decide +kernel)

private def box27686_14_gram1342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1340_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271))).map Grid.toRows)
private def box27686_14_gram1342_run0 : Option (Grid 12) := box27686_14_gram1342_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1342_run0_eq : (box27686_14_gram1340_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271)) = box27686_14_gram1342_run0 := by decide +kernel

private theorem box27686_14_gram1342_run : box27686_14_gram1340_right.bind (run row27686Orientation.signs 4 0x87a187a282a1a271) = box27686_14_gram1342_run0 :=
  box27686_14_gram1342_run0_eq

private def box27686_14_gram1342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1342_run0 0 0 1 7 (-37325438983388) false).map Grid.toRows)
private def box27686_14_gram1342_left : Option (Grid 12) := box27686_14_gram1342_leftRows.map Grid.ofRows
private theorem box27686_14_gram1342_left_eq : splitChild? row27686Orientation.signs box27686_14_gram1342_run0 0 0 1 7 (-37325438983388) false = box27686_14_gram1342_left := by decide +kernel

private def box27686_14_gram1342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram1342_run0 0 0 1 7 (-37325438983388) true).map Grid.toRows)
private def box27686_14_gram1342_right : Option (Grid 12) := box27686_14_gram1342_rightRows.map Grid.ofRows
private theorem box27686_14_gram1342_right_eq : splitChild? row27686Orientation.signs box27686_14_gram1342_run0 0 0 1 7 (-37325438983388) true = box27686_14_gram1342_right := by decide +kernel

private def box27686_14_gram1343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1342_left.bind (run row27686Orientation.signs 20 0xa8718751854175315431849071a885a784a743a781a7a38771a5a175807387a175a1a47187317531))).map Grid.toRows)
private def box27686_14_gram1343_run0 : Option (Grid 12) := box27686_14_gram1343_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1343_run0_eq : (box27686_14_gram1342_left.bind (run row27686Orientation.signs 20 0xa8718751854175315431849071a885a784a743a781a7a38771a5a175807387a175a1a47187317531)) = box27686_14_gram1343_run0 := by decide +kernel

private theorem box27686_14_gram1343_run : box27686_14_gram1342_left.bind (run row27686Orientation.signs 20 0xa8718751854175315431849071a885a784a743a781a7a38771a5a175807387a175a1a47187317531) = box27686_14_gram1343_run0 :=
  box27686_14_gram1343_run0_eq

def box27686_14_gram1343 : Tree 12 := .close 20 0xa8718751854175315431849071a885a784a743a781a7a38771a5a175807387a175a1a47187317531
private theorem box27686_14_gram1343_checked : box27686_14_gram1343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1342_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1343_run (by decide +kernel)

private def box27686_14_gram1344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1342_right.bind (run row27686Orientation.signs 32 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5a983a27182719741a621a32121306120321032a721a7a271a3212130321021a7a073914360729871a27170519731213082a732a7504376a2a37275a1a3714371))).map Grid.toRows)
private def box27686_14_gram1344_run0 : Option (Grid 12) := box27686_14_gram1344_run0Rows.map Grid.ofRows
private theorem box27686_14_gram1344_run0_eq : (box27686_14_gram1342_right.bind (run row27686Orientation.signs 32 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5a983a27182719741a621a32121306120321032a721a7a271a3212130321021a7a073914360729871a27170519731213082a732a7504376a2a37275a1a3714371)) = box27686_14_gram1344_run0 := by decide +kernel

private def box27686_14_gram1344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram1344_run0.bind (run row27686Orientation.signs 26 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5))).map Grid.toRows)
private def box27686_14_gram1344_run32 : Option (Grid 12) := box27686_14_gram1344_run32Rows.map Grid.ofRows
private theorem box27686_14_gram1344_run32_eq : (box27686_14_gram1344_run0.bind (run row27686Orientation.signs 26 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5)) = box27686_14_gram1344_run32 := by decide +kernel

private theorem box27686_14_gram1344_run : box27686_14_gram1342_right.bind (run row27686Orientation.signs 58 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5a983a27182719741a621a32121306120321032a721a7a271a3212130321021a7a073914360729871a27170519731213082a732a7504376a2a37275a1a3714371) = box27686_14_gram1344_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5a983a27182719741a621a32121306120321032a721a7a271a3212130321021a7a073914360729871a27170519731213082a732a7504376a2a37275a1a3714371 box27686_14_gram1344_run0_eq (box27686_14_gram1344_run32_eq)

def box27686_14_gram1344 : Tree 12 := .close 58 0x76217680213086b996b832a798b69675617598a3807370a2a372a032a9719571973186217621a32160212130321032a721a761a5a983a27182719741a621a32121306120321032a721a7a271a3212130321021a7a073914360729871a27170519731213082a732a7504376a2a37275a1a3714371
private theorem box27686_14_gram1344_checked : box27686_14_gram1344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1342_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram1344_run (by decide +kernel)

def box27686_14_gram1342 : Tree 12 := .split 4 0x87a187a282a1a271 1 7 (-37325438983388) box27686_14_gram1343 box27686_14_gram1344
private theorem box27686_14_gram1342_checked : box27686_14_gram1342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1340_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1342_run box27686_14_gram1342_left_eq box27686_14_gram1342_right_eq box27686_14_gram1343_checked box27686_14_gram1344_checked

def box27686_14_gram1340 : Tree 12 := .split 11 0x321082732130321021303210a2732130a37132718731 1 10 (90676120585678) box27686_14_gram1341 box27686_14_gram1342
theorem box27686_14_gram1340_checked : box27686_14_gram1340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram1304_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram1340_run box27686_14_gram1340_left_eq box27686_14_gram1340_right_eq box27686_14_gram1341_checked box27686_14_gram1342_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
