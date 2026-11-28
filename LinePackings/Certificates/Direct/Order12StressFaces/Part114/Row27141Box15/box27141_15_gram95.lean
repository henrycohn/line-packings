module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part114.Row27141Box15.Bounds

/-! # Gram checks for row 27141 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27141_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram85_right.bind (run row27141Orientation.signs 4 0x86b998b142969164))).map Grid.toRows)
private def box27141_15_gram95_run0 : Option (Grid 12) := box27141_15_gram95_run0Rows.map Grid.ofRows
private theorem box27141_15_gram95_run0_eq : (box27141_15_gram85_right.bind (run row27141Orientation.signs 4 0x86b998b142969164)) = box27141_15_gram95_run0 := by decide +kernel

private theorem box27141_15_gram95_run : box27141_15_gram85_right.bind (run row27141Orientation.signs 4 0x86b998b142969164) = box27141_15_gram95_run0 :=
  box27141_15_gram95_run0_eq

private def box27141_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram95_run0 0 0 1 6 (154716053251767) false).map Grid.toRows)
private def box27141_15_gram95_left : Option (Grid 12) := box27141_15_gram95_leftRows.map Grid.ofRows
private theorem box27141_15_gram95_left_eq : splitChild? row27141Orientation.signs box27141_15_gram95_run0 0 0 1 6 (154716053251767) false = box27141_15_gram95_left := by decide +kernel

private def box27141_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram95_run0 0 0 1 6 (154716053251767) true).map Grid.toRows)
private def box27141_15_gram95_right : Option (Grid 12) := box27141_15_gram95_rightRows.map Grid.ofRows
private theorem box27141_15_gram95_right_eq : splitChild? row27141Orientation.signs box27141_15_gram95_run0 0 0 1 6 (154716053251767) true = box27141_15_gram95_right := by decide +kernel

private def box27141_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram95_left.bind (run row27141Orientation.signs 9 0x32505261213086b185b15041b16554615061))).map Grid.toRows)
private def box27141_15_gram96_run0 : Option (Grid 12) := box27141_15_gram96_run0Rows.map Grid.ofRows
private theorem box27141_15_gram96_run0_eq : (box27141_15_gram95_left.bind (run row27141Orientation.signs 9 0x32505261213086b185b15041b16554615061)) = box27141_15_gram96_run0 := by decide +kernel

private theorem box27141_15_gram96_run : box27141_15_gram95_left.bind (run row27141Orientation.signs 9 0x32505261213086b185b15041b16554615061) = box27141_15_gram96_run0 :=
  box27141_15_gram96_run0_eq

private def box27141_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram96_run0 0 0 4 6 (-36433937253378) false).map Grid.toRows)
private def box27141_15_gram96_left : Option (Grid 12) := box27141_15_gram96_leftRows.map Grid.ofRows
private theorem box27141_15_gram96_left_eq : splitChild? row27141Orientation.signs box27141_15_gram96_run0 0 0 4 6 (-36433937253378) false = box27141_15_gram96_left := by decide +kernel

private def box27141_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram96_run0 0 0 4 6 (-36433937253378) true).map Grid.toRows)
private def box27141_15_gram96_right : Option (Grid 12) := box27141_15_gram96_rightRows.map Grid.ofRows
private theorem box27141_15_gram96_right_eq : splitChild? row27141Orientation.signs box27141_15_gram96_run0 0 0 4 6 (-36433937253378) true = box27141_15_gram96_right := by decide +kernel

private def box27141_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram96_left.bind (run row27141Orientation.signs 10 0x325095b15261504163402130a364916454616341))).map Grid.toRows)
private def box27141_15_gram97_run0 : Option (Grid 12) := box27141_15_gram97_run0Rows.map Grid.ofRows
private theorem box27141_15_gram97_run0_eq : (box27141_15_gram96_left.bind (run row27141Orientation.signs 10 0x325095b15261504163402130a364916454616341)) = box27141_15_gram97_run0 := by decide +kernel

private theorem box27141_15_gram97_run : box27141_15_gram96_left.bind (run row27141Orientation.signs 10 0x325095b15261504163402130a364916454616341) = box27141_15_gram97_run0 :=
  box27141_15_gram97_run0_eq

private def box27141_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram97_run0 0 0 1 6 (149217772812000) false).map Grid.toRows)
private def box27141_15_gram97_left : Option (Grid 12) := box27141_15_gram97_leftRows.map Grid.ofRows
private theorem box27141_15_gram97_left_eq : splitChild? row27141Orientation.signs box27141_15_gram97_run0 0 0 1 6 (149217772812000) false = box27141_15_gram97_left := by decide +kernel

private def box27141_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram97_run0 0 0 1 6 (149217772812000) true).map Grid.toRows)
private def box27141_15_gram97_right : Option (Grid 12) := box27141_15_gram97_rightRows.map Grid.ofRows
private theorem box27141_15_gram97_right_eq : splitChild? row27141Orientation.signs box27141_15_gram97_run0 0 0 1 6 (149217772812000) true = box27141_15_gram97_right := by decide +kernel

private def box27141_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram97_left.bind (run row27141Orientation.signs 32 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564a3649264b65485638463a263826352632163a6537632b481546153412160425032508640a36473648064846354635263a653865386b154615361506163416041))).map Grid.toRows)
private def box27141_15_gram98_run0 : Option (Grid 12) := box27141_15_gram98_run0Rows.map Grid.ofRows
private theorem box27141_15_gram98_run0_eq : (box27141_15_gram97_left.bind (run row27141Orientation.signs 32 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564a3649264b65485638463a263826352632163a6537632b481546153412160425032508640a36473648064846354635263a653865386b154615361506163416041)) = box27141_15_gram98_run0 := by decide +kernel

private def box27141_15_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram98_run0.bind (run row27141Orientation.signs 21 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564))).map Grid.toRows)
private def box27141_15_gram98_run32 : Option (Grid 12) := box27141_15_gram98_run32Rows.map Grid.ofRows
private theorem box27141_15_gram98_run32_eq : (box27141_15_gram98_run0.bind (run row27141Orientation.signs 21 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564)) = box27141_15_gram98_run32 := by decide +kernel

private theorem box27141_15_gram98_run : box27141_15_gram97_left.bind (run row27141Orientation.signs 53 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564a3649264b65485638463a263826352632163a6537632b481546153412160425032508640a36473648064846354635263a653865386b154615361506163416041) = box27141_15_gram98_run32 :=
  run_from_eq row27141Orientation.signs 32 21 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564a3649264b65485638463a263826352632163a6537632b481546153412160425032508640a36473648064846354635263a653865386b154615361506163416041 box27141_15_gram98_run0_eq (box27141_15_gram98_run32_eq)

def box27141_15_gram98 : Tree 12 := .close 53 0xa87686b5a8648463a65385b26382863276328532b2815341325082a773a6b2967386b695b165a8649564a3649264b65485638463a263826352632163a6537632b481546153412160425032508640a36473648064846354635263a653865386b154615361506163416041
private theorem box27141_15_gram98_checked : box27141_15_gram98.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram97_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram98_run (by decide +kernel)

private def box27141_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram97_right.bind (run row27141Orientation.signs 21 0x804132507320b2969264846398b186b15041425032506340b165a36491647062b6915461506163416041))).map Grid.toRows)
private def box27141_15_gram99_run0 : Option (Grid 12) := box27141_15_gram99_run0Rows.map Grid.ofRows
private theorem box27141_15_gram99_run0_eq : (box27141_15_gram97_right.bind (run row27141Orientation.signs 21 0x804132507320b2969264846398b186b15041425032506340b165a36491647062b6915461506163416041)) = box27141_15_gram99_run0 := by decide +kernel

private theorem box27141_15_gram99_run : box27141_15_gram97_right.bind (run row27141Orientation.signs 21 0x804132507320b2969264846398b186b15041425032506340b165a36491647062b6915461506163416041) = box27141_15_gram99_run0 :=
  box27141_15_gram99_run0_eq

private def box27141_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram99_run0 0 0 4 6 (-39712719903266) false).map Grid.toRows)
private def box27141_15_gram99_left : Option (Grid 12) := box27141_15_gram99_leftRows.map Grid.ofRows
private theorem box27141_15_gram99_left_eq : splitChild? row27141Orientation.signs box27141_15_gram99_run0 0 0 4 6 (-39712719903266) false = box27141_15_gram99_left := by decide +kernel

private def box27141_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram99_run0 0 0 4 6 (-39712719903266) true).map Grid.toRows)
private def box27141_15_gram99_right : Option (Grid 12) := box27141_15_gram99_rightRows.map Grid.ofRows
private theorem box27141_15_gram99_right_eq : splitChild? row27141Orientation.signs box27141_15_gram99_run0 0 0 4 6 (-39712719903266) true = box27141_15_gram99_right := by decide +kernel

private def box27141_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram99_left.bind (run row27141Orientation.signs 32 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7738686948463a263a653763298b182b1a891534150412160325086406340732054108694a964a364a16491648463a65350437062763254615361634160416340))).map Grid.toRows)
private def box27141_15_gram100_run0 : Option (Grid 12) := box27141_15_gram100_run0Rows.map Grid.ofRows
private theorem box27141_15_gram100_run0_eq : (box27141_15_gram99_left.bind (run row27141Orientation.signs 32 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7738686948463a263a653763298b182b1a891534150412160325086406340732054108694a964a364a16491648463a65350437062763254615361634160416340)) = box27141_15_gram100_run0 := by decide +kernel

private def box27141_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram100_run0.bind (run row27141Orientation.signs 32 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7))).map Grid.toRows)
private def box27141_15_gram100_run32 : Option (Grid 12) := box27141_15_gram100_run32Rows.map Grid.ofRows
private theorem box27141_15_gram100_run32_eq : (box27141_15_gram100_run0.bind (run row27141Orientation.signs 32 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7)) = box27141_15_gram100_run32 := by decide +kernel

private def box27141_15_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram100_run32.bind (run row27141Orientation.signs 32 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a276))).map Grid.toRows)
private def box27141_15_gram100_run64 : Option (Grid 12) := box27141_15_gram100_run64Rows.map Grid.ofRows
private theorem box27141_15_gram100_run64_eq : (box27141_15_gram100_run32.bind (run row27141Orientation.signs 32 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a276)) = box27141_15_gram100_run64 := by decide +kernel

private def box27141_15_gram100_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram100_run64.bind (run row27141Orientation.signs 5 0x74a673867364a0647064))).map Grid.toRows)
private def box27141_15_gram100_run96 : Option (Grid 12) := box27141_15_gram100_run96Rows.map Grid.ofRows
private theorem box27141_15_gram100_run96_eq : (box27141_15_gram100_run64.bind (run row27141Orientation.signs 5 0x74a673867364a0647064)) = box27141_15_gram100_run96 := by decide +kernel

private theorem box27141_15_gram100_run : box27141_15_gram99_left.bind (run row27141Orientation.signs 101 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7738686948463a263a653763298b182b1a891534150412160325086406340732054108694a964a364a16491648463a65350437062763254615361634160416340) = box27141_15_gram100_run96 :=
  run_from_eq row27141Orientation.signs 32 69 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7738686948463a263a653763298b182b1a891534150412160325086406340732054108694a964a364a16491648463a65350437062763254615361634160416340 box27141_15_gram100_run0_eq (run_from_eq row27141Orientation.signs 32 37 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7 box27141_15_gram100_run32_eq (run_from_eq row27141Orientation.signs 32 5 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a276 box27141_15_gram100_run64_eq (box27141_15_gram100_run96_eq)))

private def box27141_15_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram100_run96 0 0 1 6 (151966913031883) false).map Grid.toRows)
private def box27141_15_gram100_left : Option (Grid 12) := box27141_15_gram100_leftRows.map Grid.ofRows
private theorem box27141_15_gram100_left_eq : splitChild? row27141Orientation.signs box27141_15_gram100_run96 0 0 1 6 (151966913031883) false = box27141_15_gram100_left := by decide +kernel

private def box27141_15_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram100_run96 0 0 1 6 (151966913031883) true).map Grid.toRows)
private def box27141_15_gram100_right : Option (Grid 12) := box27141_15_gram100_rightRows.map Grid.ofRows
private theorem box27141_15_gram100_right_eq : splitChild? row27141Orientation.signs box27141_15_gram100_run96 0 0 1 6 (151966913031883) true = box27141_15_gram100_right := by decide +kernel

private def box27141_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram100_left.bind (run row27141Orientation.signs 11 0x80748064706480738463746386726072634174a07640))).map Grid.toRows)
private def box27141_15_gram101_run0 : Option (Grid 12) := box27141_15_gram101_run0Rows.map Grid.ofRows
private theorem box27141_15_gram101_run0_eq : (box27141_15_gram100_left.bind (run row27141Orientation.signs 11 0x80748064706480738463746386726072634174a07640)) = box27141_15_gram101_run0 := by decide +kernel

private theorem box27141_15_gram101_run : box27141_15_gram100_left.bind (run row27141Orientation.signs 11 0x80748064706480738463746386726072634174a07640) = box27141_15_gram101_run0 :=
  box27141_15_gram101_run0_eq

def box27141_15_gram101 : Tree 12 := .close 11 0x80748064706480738463746386726072634174a07640
private theorem box27141_15_gram101_checked : box27141_15_gram101.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram100_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram101_run (by decide +kernel)

private def box27141_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram100_right.bind (run row27141Orientation.signs 8 0x7064746360727062604174a076406340))).map Grid.toRows)
private def box27141_15_gram102_run0 : Option (Grid 12) := box27141_15_gram102_run0Rows.map Grid.ofRows
private theorem box27141_15_gram102_run0_eq : (box27141_15_gram100_right.bind (run row27141Orientation.signs 8 0x7064746360727062604174a076406340)) = box27141_15_gram102_run0 := by decide +kernel

private theorem box27141_15_gram102_run : box27141_15_gram100_right.bind (run row27141Orientation.signs 8 0x7064746360727062604174a076406340) = box27141_15_gram102_run0 :=
  box27141_15_gram102_run0_eq

def box27141_15_gram102 : Tree 12 := .close 8 0x7064746360727062604174a076406340
private theorem box27141_15_gram102_checked : box27141_15_gram102.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram100_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram102_run (by decide +kernel)

def box27141_15_gram100 : Tree 12 := .split 101 0x74a673867364a0647064a653a07260727062534174a0764063405410a2767064a07260727062506174a07640a2767064a0726072706274a07640a2767064a0727062763274a07386a2767064a0727062763274a67386a2767064763274a67386763273868694846376327386869484637632738686948463a263a65386327632534186213250541082a7738686948463a263a653763298b182b1a891534150412160325086406340732054108694a964a364a16491648463a65350437062763254615361634160416340 1 6 (151966913031883) box27141_15_gram101 box27141_15_gram102
private theorem box27141_15_gram100_checked : box27141_15_gram100.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram99_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram100_run box27141_15_gram100_left_eq box27141_15_gram100_right_eq box27141_15_gram101_checked box27141_15_gram102_checked

private def box27141_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram99_right.bind (run row27141Orientation.signs 32 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564a0647064a863a263a653863295b182b1b28154615341804121603250764082a774a6a36491649064a86384635463a2635263a653763253615061634160418640))).map Grid.toRows)
private def box27141_15_gram103_run0 : Option (Grid 12) := box27141_15_gram103_run0Rows.map Grid.ofRows
private theorem box27141_15_gram103_run0_eq : (box27141_15_gram99_right.bind (run row27141Orientation.signs 32 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564a0647064a863a263a653863295b182b1b28154615341804121603250764082a774a6a36491649064a86384635463a2635263a653763253615061634160418640)) = box27141_15_gram103_run0 := by decide +kernel

private def box27141_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram103_run0.bind (run row27141Orientation.signs 14 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564))).map Grid.toRows)
private def box27141_15_gram103_run32 : Option (Grid 12) := box27141_15_gram103_run32Rows.map Grid.ofRows
private theorem box27141_15_gram103_run32_eq : (box27141_15_gram103_run0.bind (run row27141Orientation.signs 14 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564)) = box27141_15_gram103_run32 := by decide +kernel

private theorem box27141_15_gram103_run : box27141_15_gram99_right.bind (run row27141Orientation.signs 46 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564a0647064a863a263a653863295b182b1b28154615341804121603250764082a774a6a36491649064a86384635463a2635263a653763253615061634160418640) = box27141_15_gram103_run32 :=
  run_from_eq row27141Orientation.signs 32 14 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564a0647064a863a263a653863295b182b1b28154615341804121603250764082a774a6a36491649064a86384635463a2635263a653763253615061634160418640 box27141_15_gram103_run0_eq (box27141_15_gram103_run32_eq)

def box27141_15_gram103 : Tree 12 := .close 46 0x976292b1b28197a021b882a7a08797a6b296a876b69590a4a9649564a0647064a863a263a653863295b182b1b28154615341804121603250764082a774a6a36491649064a86384635463a2635263a653763253615061634160418640
private theorem box27141_15_gram103_checked : box27141_15_gram103.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram103_run (by decide +kernel)

def box27141_15_gram99 : Tree 12 := .split 21 0x804132507320b2969264846398b186b15041425032506340b165a36491647062b6915461506163416041 4 6 (-39712719903266) box27141_15_gram100 box27141_15_gram103
private theorem box27141_15_gram99_checked : box27141_15_gram99.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram99_run box27141_15_gram99_left_eq box27141_15_gram99_right_eq box27141_15_gram100_checked box27141_15_gram103_checked

def box27141_15_gram97 : Tree 12 := .split 10 0x325095b15261504163402130a364916454616341 1 6 (149217772812000) box27141_15_gram98 box27141_15_gram99
private theorem box27141_15_gram97_checked : box27141_15_gram97.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram97_run box27141_15_gram97_left_eq box27141_15_gram97_right_eq box27141_15_gram98_checked box27141_15_gram99_checked

private def box27141_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram96_right.bind (run row27141Orientation.signs 32 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a653763253415041325086407386b6959564a3647364806484635263a653763295b154615341425032508640a36473649164806484635463526150616341604163402130))).map Grid.toRows)
private def box27141_15_gram104_run0 : Option (Grid 12) := box27141_15_gram104_run0Rows.map Grid.ofRows
private theorem box27141_15_gram104_run0_eq : (box27141_15_gram96_right.bind (run row27141Orientation.signs 32 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a653763253415041325086407386b6959564a3647364806484635263a653763295b154615341425032508640a36473649164806484635463526150616341604163402130)) = box27141_15_gram104_run0 := by decide +kernel

private def box27141_15_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram104_run0.bind (run row27141Orientation.signs 29 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a6537632))).map Grid.toRows)
private def box27141_15_gram104_run32 : Option (Grid 12) := box27141_15_gram104_run32Rows.map Grid.ofRows
private theorem box27141_15_gram104_run32_eq : (box27141_15_gram104_run0.bind (run row27141Orientation.signs 29 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a6537632)) = box27141_15_gram104_run32 := by decide +kernel

private theorem box27141_15_gram104_run : box27141_15_gram96_right.bind (run row27141Orientation.signs 61 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a653763253415041325086407386b6959564a3647364806484635263a653763295b154615341425032508640a36473649164806484635463526150616341604163402130) = box27141_15_gram104_run32 :=
  run_from_eq row27141Orientation.signs 32 29 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a653763253415041325086407386b6959564a3647364806484635263a653763295b154615341425032508640a36473649164806484635463526150616341604163402130 box27141_15_gram104_run0_eq (box27141_15_gram104_run32_eq)

def box27141_15_gram104 : Tree 12 := .close 61 0x64724251521021b882a774a6a8648463a653a2538632763286b182b1b2813250213082a773a6b2967386b165a864a3649264a2635263a653763253415041325086407386b6959564a3647364806484635263a653763295b154615341425032508640a36473649164806484635463526150616341604163402130
private theorem box27141_15_gram104_checked : box27141_15_gram104.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram96_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram104_run (by decide +kernel)

def box27141_15_gram96 : Tree 12 := .split 9 0x32505261213086b185b15041b16554615061 4 6 (-36433937253378) box27141_15_gram97 box27141_15_gram104
private theorem box27141_15_gram96_checked : box27141_15_gram96.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram96_run box27141_15_gram96_left_eq box27141_15_gram96_right_eq box27141_15_gram97_checked box27141_15_gram104_checked

private def box27141_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram95_right.bind (run row27141Orientation.signs 16 0x7320706276323250526350413250734063407062b69154615261506163416041))).map Grid.toRows)
private def box27141_15_gram105_run0 : Option (Grid 12) := box27141_15_gram105_run0Rows.map Grid.ofRows
private theorem box27141_15_gram105_run0_eq : (box27141_15_gram95_right.bind (run row27141Orientation.signs 16 0x7320706276323250526350413250734063407062b69154615261506163416041)) = box27141_15_gram105_run0 := by decide +kernel

private theorem box27141_15_gram105_run : box27141_15_gram95_right.bind (run row27141Orientation.signs 16 0x7320706276323250526350413250734063407062b69154615261506163416041) = box27141_15_gram105_run0 :=
  box27141_15_gram105_run0_eq

private def box27141_15_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram105_run0 0 0 4 6 (-36433937253378) false).map Grid.toRows)
private def box27141_15_gram105_left : Option (Grid 12) := box27141_15_gram105_leftRows.map Grid.ofRows
private theorem box27141_15_gram105_left_eq : splitChild? row27141Orientation.signs box27141_15_gram105_run0 0 0 4 6 (-36433937253378) false = box27141_15_gram105_left := by decide +kernel

private def box27141_15_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram105_run0 0 0 4 6 (-36433937253378) true).map Grid.toRows)
private def box27141_15_gram105_right : Option (Grid 12) := box27141_15_gram105_rightRows.map Grid.ofRows
private theorem box27141_15_gram105_right_eq : splitChild? row27141Orientation.signs box27141_15_gram105_run0 0 0 4 6 (-36433937253378) true = box27141_15_gram105_right := by decide +kernel

private def box27141_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram105_left.bind (run row27141Orientation.signs 32 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a276706454635263a653a07270625341764074a6a27670645463a263a6537062763253415041325063407320541074a6a364a65350437062763254615361634160416340))).map Grid.toRows)
private def box27141_15_gram106_run0 : Option (Grid 12) := box27141_15_gram106_run0Rows.map Grid.ofRows
private theorem box27141_15_gram106_run0_eq : (box27141_15_gram105_left.bind (run row27141Orientation.signs 32 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a276706454635263a653a07270625341764074a6a27670645463a263a6537062763253415041325063407320541074a6a364a65350437062763254615361634160416340)) = box27141_15_gram106_run0 := by decide +kernel

private def box27141_15_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram106_run0.bind (run row27141Orientation.signs 25 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a2767064))).map Grid.toRows)
private def box27141_15_gram106_run32 : Option (Grid 12) := box27141_15_gram106_run32Rows.map Grid.ofRows
private theorem box27141_15_gram106_run32_eq : (box27141_15_gram106_run0.bind (run row27141Orientation.signs 25 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a2767064)) = box27141_15_gram106_run32 := by decide +kernel

private theorem box27141_15_gram106_run : box27141_15_gram105_left.bind (run row27141Orientation.signs 57 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a276706454635263a653a07270625341764074a6a27670645463a263a6537062763253415041325063407320541074a6a364a65350437062763254615361634160416340) = box27141_15_gram106_run32 :=
  run_from_eq row27141Orientation.signs 32 25 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a276706454635263a653a07270625341764074a6a27670645463a263a6537062763253415041325063407320541074a6a364a65350437062763254615361634160416340 box27141_15_gram106_run0_eq (box27141_15_gram106_run32_eq)

def box27141_15_gram106 : Tree 12 := .close 57 0xa670a640a064a653a07260727062534176a07640a27670645463a263a653a07274627062534174a04250764074a6a276706454635263a653a07270625341764074a6a27670645463a263a6537062763253415041325063407320541074a6a364a65350437062763254615361634160416340
private theorem box27141_15_gram106_checked : box27141_15_gram106.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram105_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram106_run (by decide +kernel)

private def box27141_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram105_right.bind (run row27141Orientation.signs 1 0x6340))).map Grid.toRows)
private def box27141_15_gram107_run0 : Option (Grid 12) := box27141_15_gram107_run0Rows.map Grid.ofRows
private theorem box27141_15_gram107_run0_eq : (box27141_15_gram105_right.bind (run row27141Orientation.signs 1 0x6340)) = box27141_15_gram107_run0 := by decide +kernel

private theorem box27141_15_gram107_run : box27141_15_gram105_right.bind (run row27141Orientation.signs 1 0x6340) = box27141_15_gram107_run0 :=
  box27141_15_gram107_run0_eq

private def box27141_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram107_run0 0 0 1 6 (160214333691534) false).map Grid.toRows)
private def box27141_15_gram107_left : Option (Grid 12) := box27141_15_gram107_leftRows.map Grid.ofRows
private theorem box27141_15_gram107_left_eq : splitChild? row27141Orientation.signs box27141_15_gram107_run0 0 0 1 6 (160214333691534) false = box27141_15_gram107_left := by decide +kernel

private def box27141_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram107_run0 0 0 1 6 (160214333691534) true).map Grid.toRows)
private def box27141_15_gram107_right : Option (Grid 12) := box27141_15_gram107_rightRows.map Grid.ofRows
private theorem box27141_15_gram107_right_eq : splitChild? row27141Orientation.signs box27141_15_gram107_run0 0 0 1 6 (160214333691534) true = box27141_15_gram107_right := by decide +kernel

private def box27141_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram107_left.bind (run row27141Orientation.signs 25 0x7064732074a6a276a263a6538043763253413250732054107062763286b150413250b165a3648463526386b1546150616341))).map Grid.toRows)
private def box27141_15_gram108_run0 : Option (Grid 12) := box27141_15_gram108_run0Rows.map Grid.ofRows
private theorem box27141_15_gram108_run0_eq : (box27141_15_gram107_left.bind (run row27141Orientation.signs 25 0x7064732074a6a276a263a6538043763253413250732054107062763286b150413250b165a3648463526386b1546150616341)) = box27141_15_gram108_run0 := by decide +kernel

private theorem box27141_15_gram108_run : box27141_15_gram107_left.bind (run row27141Orientation.signs 25 0x7064732074a6a276a263a6538043763253413250732054107062763286b150413250b165a3648463526386b1546150616341) = box27141_15_gram108_run0 :=
  box27141_15_gram108_run0_eq

private def box27141_15_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram108_run0 0 0 4 6 (-33155154603490) false).map Grid.toRows)
private def box27141_15_gram108_left : Option (Grid 12) := box27141_15_gram108_leftRows.map Grid.ofRows
private theorem box27141_15_gram108_left_eq : splitChild? row27141Orientation.signs box27141_15_gram108_run0 0 0 4 6 (-33155154603490) false = box27141_15_gram108_left := by decide +kernel

private def box27141_15_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27141Orientation.signs box27141_15_gram108_run0 0 0 4 6 (-33155154603490) true).map Grid.toRows)
private def box27141_15_gram108_right : Option (Grid 12) := box27141_15_gram108_rightRows.map Grid.ofRows
private theorem box27141_15_gram108_right_eq : splitChild? row27141Orientation.signs box27141_15_gram108_run0 0 0 4 6 (-33155154603490) true = box27141_15_gram108_right := by decide +kernel

private def box27141_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram108_left.bind (run row27141Orientation.signs 32 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a07274627062534174a042503250764074a6a276a06470645463a2635263a653a072706253417640634074a65463a263a65350437062763254615361634160416340))).map Grid.toRows)
private def box27141_15_gram109_run0 : Option (Grid 12) := box27141_15_gram109_run0Rows.map Grid.ofRows
private theorem box27141_15_gram109_run0_eq : (box27141_15_gram108_left.bind (run row27141Orientation.signs 32 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a07274627062534174a042503250764074a6a276a06470645463a2635263a653a072706253417640634074a65463a263a65350437062763254615361634160416340)) = box27141_15_gram109_run0 := by decide +kernel

private def box27141_15_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram109_run0.bind (run row27141Orientation.signs 20 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a072))).map Grid.toRows)
private def box27141_15_gram109_run32 : Option (Grid 12) := box27141_15_gram109_run32Rows.map Grid.ofRows
private theorem box27141_15_gram109_run32_eq : (box27141_15_gram109_run0.bind (run row27141Orientation.signs 20 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a072)) = box27141_15_gram109_run32 := by decide +kernel

private theorem box27141_15_gram109_run : box27141_15_gram108_left.bind (run row27141Orientation.signs 52 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a07274627062534174a042503250764074a6a276a06470645463a2635263a653a072706253417640634074a65463a263a65350437062763254615361634160416340) = box27141_15_gram109_run32 :=
  run_from_eq row27141Orientation.signs 32 20 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a07274627062534174a042503250764074a6a276a06470645463a2635263a653a072706253417640634074a65463a263a65350437062763254615361634160416340 box27141_15_gram109_run0_eq (box27141_15_gram109_run32_eq)

def box27141_15_gram109 : Tree 12 := .close 52 0x72a0a270a276a0647064a653a07260727062534174a0764074a6a276a06470645463a263a653a07274627062534174a042503250764074a6a276a06470645463a2635263a653a072706253417640634074a65463a263a65350437062763254615361634160416340
private theorem box27141_15_gram109_checked : box27141_15_gram109.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram108_left = true :=
  Tree.checkToFrom_close_eq box27141_15_gram109_run (by decide +kernel)

private def box27141_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram108_right.bind (run row27141Orientation.signs 32 0x20a7a287829670a48674a074a8649264a064a263a65386727462706298b1534174a042503250764082a774a6a3649164a0647064a86384635463a2635263a653a0727062763253615061634160418640))).map Grid.toRows)
private def box27141_15_gram110_run0 : Option (Grid 12) := box27141_15_gram110_run0Rows.map Grid.ofRows
private theorem box27141_15_gram110_run0_eq : (box27141_15_gram108_right.bind (run row27141Orientation.signs 32 0x20a7a287829670a48674a074a8649264a064a263a65386727462706298b1534174a042503250764082a774a6a3649164a0647064a86384635463a2635263a653a0727062763253615061634160418640)) = box27141_15_gram110_run0 := by decide +kernel

private def box27141_15_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram110_run0.bind (run row27141Orientation.signs 8 0x20a7a287829670a48674a074a8649264))).map Grid.toRows)
private def box27141_15_gram110_run32 : Option (Grid 12) := box27141_15_gram110_run32Rows.map Grid.ofRows
private theorem box27141_15_gram110_run32_eq : (box27141_15_gram110_run0.bind (run row27141Orientation.signs 8 0x20a7a287829670a48674a074a8649264)) = box27141_15_gram110_run32 := by decide +kernel

private theorem box27141_15_gram110_run : box27141_15_gram108_right.bind (run row27141Orientation.signs 40 0x20a7a287829670a48674a074a8649264a064a263a65386727462706298b1534174a042503250764082a774a6a3649164a0647064a86384635463a2635263a653a0727062763253615061634160418640) = box27141_15_gram110_run32 :=
  run_from_eq row27141Orientation.signs 32 8 0x20a7a287829670a48674a074a8649264a064a263a65386727462706298b1534174a042503250764082a774a6a3649164a0647064a86384635463a2635263a653a0727062763253615061634160418640 box27141_15_gram110_run0_eq (box27141_15_gram110_run32_eq)

def box27141_15_gram110 : Tree 12 := .close 40 0x20a7a287829670a48674a074a8649264a064a263a65386727462706298b1534174a042503250764082a774a6a3649164a0647064a86384635463a2635263a653a0727062763253615061634160418640
private theorem box27141_15_gram110_checked : box27141_15_gram110.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram108_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram110_run (by decide +kernel)

def box27141_15_gram108 : Tree 12 := .split 25 0x7064732074a6a276a263a6538043763253413250732054107062763286b150413250b165a3648463526386b1546150616341 4 6 (-33155154603490) box27141_15_gram109 box27141_15_gram110
private theorem box27141_15_gram108_checked : box27141_15_gram108.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram107_left = true :=
  Tree.checkToFrom_split_eq box27141_15_gram108_run box27141_15_gram108_left_eq box27141_15_gram108_right_eq box27141_15_gram109_checked box27141_15_gram110_checked

private def box27141_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram107_right.bind (run row27141Orientation.signs 32 0xa074a064a65363727462706274a042503250764074a673a6a076a06470645263a653706253415041325076406340541074a6a364a6537062763254615361506163416041))).map Grid.toRows)
private def box27141_15_gram111_run0 : Option (Grid 12) := box27141_15_gram111_run0Rows.map Grid.ofRows
private theorem box27141_15_gram111_run0_eq : (box27141_15_gram107_right.bind (run row27141Orientation.signs 32 0xa074a064a65363727462706274a042503250764074a673a6a076a06470645263a653706253415041325076406340541074a6a364a6537062763254615361506163416041)) = box27141_15_gram111_run0 := by decide +kernel

private def box27141_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27141_15_gram111_run0.bind (run row27141Orientation.signs 2 0xa074a064))).map Grid.toRows)
private def box27141_15_gram111_run32 : Option (Grid 12) := box27141_15_gram111_run32Rows.map Grid.ofRows
private theorem box27141_15_gram111_run32_eq : (box27141_15_gram111_run0.bind (run row27141Orientation.signs 2 0xa074a064)) = box27141_15_gram111_run32 := by decide +kernel

private theorem box27141_15_gram111_run : box27141_15_gram107_right.bind (run row27141Orientation.signs 34 0xa074a064a65363727462706274a042503250764074a673a6a076a06470645263a653706253415041325076406340541074a6a364a6537062763254615361506163416041) = box27141_15_gram111_run32 :=
  run_from_eq row27141Orientation.signs 32 2 0xa074a064a65363727462706274a042503250764074a673a6a076a06470645263a653706253415041325076406340541074a6a364a6537062763254615361506163416041 box27141_15_gram111_run0_eq (box27141_15_gram111_run32_eq)

def box27141_15_gram111 : Tree 12 := .close 34 0xa074a064a65363727462706274a042503250764074a673a6a076a06470645263a653706253415041325076406340541074a6a364a6537062763254615361506163416041
private theorem box27141_15_gram111_checked : box27141_15_gram111.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box27141_15_gram111_run (by decide +kernel)

def box27141_15_gram107 : Tree 12 := .split 1 0x6340 1 6 (160214333691534) box27141_15_gram108 box27141_15_gram111
private theorem box27141_15_gram107_checked : box27141_15_gram107.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram105_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram107_run box27141_15_gram107_left_eq box27141_15_gram107_right_eq box27141_15_gram108_checked box27141_15_gram111_checked

def box27141_15_gram105 : Tree 12 := .split 16 0x7320706276323250526350413250734063407062b69154615261506163416041 4 6 (-36433937253378) box27141_15_gram106 box27141_15_gram107
private theorem box27141_15_gram105_checked : box27141_15_gram105.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram105_run box27141_15_gram105_left_eq box27141_15_gram105_right_eq box27141_15_gram106_checked box27141_15_gram107_checked

def box27141_15_gram95 : Tree 12 := .split 4 0x86b998b142969164 1 6 (154716053251767) box27141_15_gram96 box27141_15_gram105
theorem box27141_15_gram95_checked : box27141_15_gram95.checkToFrom row27141Orientation.signs (fun _ => false) box27141_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box27141_15_gram95_run box27141_15_gram95_left_eq box27141_15_gram95_right_eq box27141_15_gram96_checked box27141_15_gram105_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
