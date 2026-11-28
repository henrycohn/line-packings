module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box12.Bounds

/-! # Gram checks for row 8145 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_12_gram16_run : box8145_12_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram0_right

private def box8145_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram0_right 0 0 4 5 (106748780204937) false).map Grid.toRows)
private def box8145_12_gram16_left : Option (Grid 12) := box8145_12_gram16_leftRows.map Grid.ofRows
private theorem box8145_12_gram16_left_eq : splitChild? row8145Orientation.signs box8145_12_gram0_right 0 0 4 5 (106748780204937) false = box8145_12_gram16_left := by decide +kernel

private def box8145_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram0_right 0 0 4 5 (106748780204937) true).map Grid.toRows)
private def box8145_12_gram16_right : Option (Grid 12) := box8145_12_gram16_rightRows.map Grid.ofRows
private theorem box8145_12_gram16_right_eq : splitChild? row8145Orientation.signs box8145_12_gram0_right 0 0 4 5 (106748780204937) true = box8145_12_gram16_right := by decide +kernel

private theorem box8145_12_gram17_run : box8145_12_gram16_left.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram16_left :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram16_left

private def box8145_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram16_left 0 0 5 6 (105492333117638) false).map Grid.toRows)
private def box8145_12_gram17_left : Option (Grid 12) := box8145_12_gram17_leftRows.map Grid.ofRows
private theorem box8145_12_gram17_left_eq : splitChild? row8145Orientation.signs box8145_12_gram16_left 0 0 5 6 (105492333117638) false = box8145_12_gram17_left := by decide +kernel

private def box8145_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram16_left 0 0 5 6 (105492333117638) true).map Grid.toRows)
private def box8145_12_gram17_right : Option (Grid 12) := box8145_12_gram17_rightRows.map Grid.ofRows
private theorem box8145_12_gram17_right_eq : splitChild? row8145Orientation.signs box8145_12_gram16_left 0 0 5 6 (105492333117638) true = box8145_12_gram17_right := by decide +kernel

private def box8145_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram17_left.bind (run row8145Orientation.signs 2 0x82a5a265))).map Grid.toRows)
private def box8145_12_gram18_run0 : Option (Grid 12) := box8145_12_gram18_run0Rows.map Grid.ofRows
private theorem box8145_12_gram18_run0_eq : (box8145_12_gram17_left.bind (run row8145Orientation.signs 2 0x82a5a265)) = box8145_12_gram18_run0 := by decide +kernel

private theorem box8145_12_gram18_run : box8145_12_gram17_left.bind (run row8145Orientation.signs 2 0x82a5a265) = box8145_12_gram18_run0 :=
  box8145_12_gram18_run0_eq

private def box8145_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram18_run0 0 0 1 5 (138796424582922) false).map Grid.toRows)
private def box8145_12_gram18_left : Option (Grid 12) := box8145_12_gram18_leftRows.map Grid.ofRows
private theorem box8145_12_gram18_left_eq : splitChild? row8145Orientation.signs box8145_12_gram18_run0 0 0 1 5 (138796424582922) false = box8145_12_gram18_left := by decide +kernel

private def box8145_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram18_run0 0 0 1 5 (138796424582922) true).map Grid.toRows)
private def box8145_12_gram18_right : Option (Grid 12) := box8145_12_gram18_rightRows.map Grid.ofRows
private theorem box8145_12_gram18_right_eq : splitChild? row8145Orientation.signs box8145_12_gram18_run0 0 0 1 5 (138796424582922) true = box8145_12_gram18_right := by decide +kernel

private theorem box8145_12_gram19_run : box8145_12_gram18_left.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram18_left :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram18_left

private def box8145_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram18_left 0 0 4 5 (66668470844697) false).map Grid.toRows)
private def box8145_12_gram19_left : Option (Grid 12) := box8145_12_gram19_leftRows.map Grid.ofRows
private theorem box8145_12_gram19_left_eq : splitChild? row8145Orientation.signs box8145_12_gram18_left 0 0 4 5 (66668470844697) false = box8145_12_gram19_left := by decide +kernel

private def box8145_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram18_left 0 0 4 5 (66668470844697) true).map Grid.toRows)
private def box8145_12_gram19_right : Option (Grid 12) := box8145_12_gram19_rightRows.map Grid.ofRows
private theorem box8145_12_gram19_right_eq : splitChild? row8145Orientation.signs box8145_12_gram18_left 0 0 4 5 (66668470844697) true = box8145_12_gram19_right := by decide +kernel

private theorem box8145_12_gram20_run : box8145_12_gram19_left.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram19_left :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram19_left

private def box8145_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram19_left 0 0 5 6 (66040247301048) false).map Grid.toRows)
private def box8145_12_gram20_left : Option (Grid 12) := box8145_12_gram20_leftRows.map Grid.ofRows
private theorem box8145_12_gram20_left_eq : splitChild? row8145Orientation.signs box8145_12_gram19_left 0 0 5 6 (66040247301048) false = box8145_12_gram20_left := by decide +kernel

private def box8145_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram19_left 0 0 5 6 (66040247301048) true).map Grid.toRows)
private def box8145_12_gram20_right : Option (Grid 12) := box8145_12_gram20_rightRows.map Grid.ofRows
private theorem box8145_12_gram20_right_eq : splitChild? row8145Orientation.signs box8145_12_gram19_left 0 0 5 6 (66040247301048) true = box8145_12_gram20_right := by decide +kernel

private def box8145_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram20_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_12_gram21_run0 : Option (Grid 12) := box8145_12_gram21_run0Rows.map Grid.ofRows
private theorem box8145_12_gram21_run0_eq : (box8145_12_gram20_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_12_gram21_run0 := by decide +kernel

private theorem box8145_12_gram21_run : box8145_12_gram20_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_12_gram21_run0 :=
  box8145_12_gram21_run0_eq

def box8145_12_gram21 : Tree 12 := .close 2 0xa652a265
private theorem box8145_12_gram21_checked : box8145_12_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram20_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram21_run (by decide +kernel)

private def box8145_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram20_right.bind (run row8145Orientation.signs 3 0x74b8b465a265))).map Grid.toRows)
private def box8145_12_gram22_run0 : Option (Grid 12) := box8145_12_gram22_run0Rows.map Grid.ofRows
private theorem box8145_12_gram22_run0_eq : (box8145_12_gram20_right.bind (run row8145Orientation.signs 3 0x74b8b465a265)) = box8145_12_gram22_run0 := by decide +kernel

private theorem box8145_12_gram22_run : box8145_12_gram20_right.bind (run row8145Orientation.signs 3 0x74b8b465a265) = box8145_12_gram22_run0 :=
  box8145_12_gram22_run0_eq

private def box8145_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram22_run0 0 0 1 5 (103899361910063) false).map Grid.toRows)
private def box8145_12_gram22_left : Option (Grid 12) := box8145_12_gram22_leftRows.map Grid.ofRows
private theorem box8145_12_gram22_left_eq : splitChild? row8145Orientation.signs box8145_12_gram22_run0 0 0 1 5 (103899361910063) false = box8145_12_gram22_left := by decide +kernel

private def box8145_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram22_run0 0 0 1 5 (103899361910063) true).map Grid.toRows)
private def box8145_12_gram22_right : Option (Grid 12) := box8145_12_gram22_rightRows.map Grid.ofRows
private theorem box8145_12_gram22_right_eq : splitChild? row8145Orientation.signs box8145_12_gram22_run0 0 0 1 5 (103899361910063) true = box8145_12_gram22_right := by decide +kernel

private def box8145_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram22_left.bind (run row8145Orientation.signs 10 0x5042405150424051504240515042405150424051))).map Grid.toRows)
private def box8145_12_gram23_run0 : Option (Grid 12) := box8145_12_gram23_run0Rows.map Grid.ofRows
private theorem box8145_12_gram23_run0_eq : (box8145_12_gram22_left.bind (run row8145Orientation.signs 10 0x5042405150424051504240515042405150424051)) = box8145_12_gram23_run0 := by decide +kernel

private theorem box8145_12_gram23_run : box8145_12_gram22_left.bind (run row8145Orientation.signs 10 0x5042405150424051504240515042405150424051) = box8145_12_gram23_run0 :=
  box8145_12_gram23_run0_eq

private def box8145_12_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram23_run0 0 0 4 5 (46628316164577) false).map Grid.toRows)
private def box8145_12_gram23_left : Option (Grid 12) := box8145_12_gram23_leftRows.map Grid.ofRows
private theorem box8145_12_gram23_left_eq : splitChild? row8145Orientation.signs box8145_12_gram23_run0 0 0 4 5 (46628316164577) false = box8145_12_gram23_left := by decide +kernel

private def box8145_12_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram23_run0 0 0 4 5 (46628316164577) true).map Grid.toRows)
private def box8145_12_gram23_right : Option (Grid 12) := box8145_12_gram23_rightRows.map Grid.ofRows
private theorem box8145_12_gram23_right_eq : splitChild? row8145Orientation.signs box8145_12_gram23_run0 0 0 4 5 (46628316164577) true = box8145_12_gram23_right := by decide +kernel

private def box8145_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram23_left.bind (run row8145Orientation.signs 32 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387b3858165a36283424351405153418241932163212130632053104310321086b982a974b8b4958165965486549254915421546054504240519341504121404310))).map Grid.toRows)
private def box8145_12_gram24_run0 : Option (Grid 12) := box8145_12_gram24_run0Rows.map Grid.ofRows
private theorem box8145_12_gram24_run0_eq : (box8145_12_gram23_left.bind (run row8145Orientation.signs 32 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387b3858165a36283424351405153418241932163212130632053104310321086b982a974b8b4958165965486549254915421546054504240519341504121404310)) = box8145_12_gram24_run0 := by decide +kernel

private def box8145_12_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram24_run0.bind (run row8145Orientation.signs 20 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387))).map Grid.toRows)
private def box8145_12_gram24_run32 : Option (Grid 12) := box8145_12_gram24_run32Rows.map Grid.ofRows
private theorem box8145_12_gram24_run32_eq : (box8145_12_gram24_run0.bind (run row8145Orientation.signs 20 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387)) = box8145_12_gram24_run32 := by decide +kernel

private theorem box8145_12_gram24_run : box8145_12_gram23_left.bind (run row8145Orientation.signs 52 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387b3858165a36283424351405153418241932163212130632053104310321086b982a974b8b4958165965486549254915421546054504240519341504121404310) = box8145_12_gram24_run32 :=
  run_from_eq row8145Orientation.signs 32 20 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387b3858165a36283424351405153418241932163212130632053104310321086b982a974b8b4958165965486549254915421546054504240519341504121404310 box8145_12_gram24_run0_eq (box8145_12_gram24_run32_eq)

def box8145_12_gram24 : Tree 12 := .close 52 0x5421213032a9a39893a742a6a46597a392a3a473a39293824382824121304310321093b7b387a387b3858165a36283424351405153418241932163212130632053104310321086b982a974b8b4958165965486549254915421546054504240519341504121404310
private theorem box8145_12_gram24_checked : box8145_12_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram23_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram24_run (by decide +kernel)

private def box8145_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram23_right.bind (run row8145Orientation.signs 32 0x704343727042743240517241713021304310321072a970a92184726490548192a062a052504282919051605140512130321082a974b8b4658165925482549154215450424051))).map Grid.toRows)
private def box8145_12_gram25_run0 : Option (Grid 12) := box8145_12_gram25_run0Rows.map Grid.ofRows
private theorem box8145_12_gram25_run0_eq : (box8145_12_gram23_right.bind (run row8145Orientation.signs 32 0x704343727042743240517241713021304310321072a970a92184726490548192a062a052504282919051605140512130321082a974b8b4658165925482549154215450424051)) = box8145_12_gram25_run0 := by decide +kernel

private def box8145_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram25_run0.bind (run row8145Orientation.signs 3 0x704343727042))).map Grid.toRows)
private def box8145_12_gram25_run32 : Option (Grid 12) := box8145_12_gram25_run32Rows.map Grid.ofRows
private theorem box8145_12_gram25_run32_eq : (box8145_12_gram25_run0.bind (run row8145Orientation.signs 3 0x704343727042)) = box8145_12_gram25_run32 := by decide +kernel

private theorem box8145_12_gram25_run : box8145_12_gram23_right.bind (run row8145Orientation.signs 35 0x704343727042743240517241713021304310321072a970a92184726490548192a062a052504282919051605140512130321082a974b8b4658165925482549154215450424051) = box8145_12_gram25_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x704343727042743240517241713021304310321072a970a92184726490548192a062a052504282919051605140512130321082a974b8b4658165925482549154215450424051 box8145_12_gram25_run0_eq (box8145_12_gram25_run32_eq)

def box8145_12_gram25 : Tree 12 := .close 35 0x704343727042743240517241713021304310321072a970a92184726490548192a062a052504282919051605140512130321082a974b8b4658165925482549154215450424051
private theorem box8145_12_gram25_checked : box8145_12_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram23_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram25_run (by decide +kernel)

def box8145_12_gram23 : Tree 12 := .split 10 0x5042405150424051504240515042405150424051 4 5 (46628316164577) box8145_12_gram24 box8145_12_gram25
private theorem box8145_12_gram23_checked : box8145_12_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram22_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram23_run box8145_12_gram23_left_eq box8145_12_gram23_right_eq box8145_12_gram24_checked box8145_12_gram25_checked

private def box8145_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram22_right.bind (run row8145Orientation.signs 32 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a7504290514051703171307031713070a9a05250429051405150417031713070a9a05250429051405150424051504150424051504150424051904150419154504240515041))).map Grid.toRows)
private def box8145_12_gram26_run0 : Option (Grid 12) := box8145_12_gram26_run0Rows.map Grid.ofRows
private theorem box8145_12_gram26_run0_eq : (box8145_12_gram22_right.bind (run row8145Orientation.signs 32 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a7504290514051703171307031713070a9a05250429051405150417031713070a9a05250429051405150424051504150424051504150424051904150419154504240515041)) = box8145_12_gram26_run0 := by decide +kernel

private def box8145_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram26_run0.bind (run row8145Orientation.signs 30 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a750429051))).map Grid.toRows)
private def box8145_12_gram26_run32 : Option (Grid 12) := box8145_12_gram26_run32Rows.map Grid.ofRows
private theorem box8145_12_gram26_run32_eq : (box8145_12_gram26_run0.bind (run row8145Orientation.signs 30 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a750429051)) = box8145_12_gram26_run32 := by decide +kernel

private theorem box8145_12_gram26_run : box8145_12_gram22_right.bind (run row8145Orientation.signs 62 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a7504290514051703171307031713070a9a05250429051405150417031713070a9a05250429051405150424051504150424051504150424051904150419154504240515041) = box8145_12_gram26_run32 :=
  run_from_eq row8145Orientation.signs 32 30 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a7504290514051703171307031713070a9a05250429051405150417031713070a9a05250429051405150424051504150424051504150424051904150419154504240515041 box8145_12_gram26_run0_eq (box8145_12_gram26_run32_eq)

private def box8145_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram26_run32 0 0 4 5 (46628316164577) false).map Grid.toRows)
private def box8145_12_gram26_left : Option (Grid 12) := box8145_12_gram26_leftRows.map Grid.ofRows
private theorem box8145_12_gram26_left_eq : splitChild? row8145Orientation.signs box8145_12_gram26_run32 0 0 4 5 (46628316164577) false = box8145_12_gram26_left := by decide +kernel

private def box8145_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram26_run32 0 0 4 5 (46628316164577) true).map Grid.toRows)
private def box8145_12_gram26_right : Option (Grid 12) := box8145_12_gram26_rightRows.map Grid.ofRows
private theorem box8145_12_gram26_right_eq : splitChild? row8145Orientation.signs box8145_12_gram26_run32 0 0 4 5 (46628316164577) true = box8145_12_gram26_right := by decide +kernel

private def box8145_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram26_left.bind (run row8145Orientation.signs 1 0x5410))).map Grid.toRows)
private def box8145_12_gram27_run0 : Option (Grid 12) := box8145_12_gram27_run0Rows.map Grid.ofRows
private theorem box8145_12_gram27_run0_eq : (box8145_12_gram26_left.bind (run row8145Orientation.signs 1 0x5410)) = box8145_12_gram27_run0 := by decide +kernel

private theorem box8145_12_gram27_run : box8145_12_gram26_left.bind (run row8145Orientation.signs 1 0x5410) = box8145_12_gram27_run0 :=
  box8145_12_gram27_run0_eq

def box8145_12_gram27 : Tree 12 := .close 1 0x5410
private theorem box8145_12_gram27_checked : box8145_12_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram27_run (by decide +kernel)

private def box8145_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram26_right.bind (run row8145Orientation.signs 1 0x5410))).map Grid.toRows)
private def box8145_12_gram28_run0 : Option (Grid 12) := box8145_12_gram28_run0Rows.map Grid.ofRows
private theorem box8145_12_gram28_run0_eq : (box8145_12_gram26_right.bind (run row8145Orientation.signs 1 0x5410)) = box8145_12_gram28_run0 := by decide +kernel

private theorem box8145_12_gram28_run : box8145_12_gram26_right.bind (run row8145Orientation.signs 1 0x5410) = box8145_12_gram28_run0 :=
  box8145_12_gram28_run0_eq

def box8145_12_gram28 : Tree 12 := .close 1 0x5410
private theorem box8145_12_gram28_checked : box8145_12_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram28_run (by decide +kernel)

def box8145_12_gram26 : Tree 12 := .split 62 0x40a7746575417041a470a740713070a990a7704370417130431070a990a7a0525042905140517041713070a990a770415041713070a990a7504290514051703171307031713070a9a05250429051405150417031713070a9a05250429051405150424051504150424051504150424051904150419154504240515041 4 5 (46628316164577) box8145_12_gram27 box8145_12_gram28
private theorem box8145_12_gram26_checked : box8145_12_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram26_run box8145_12_gram26_left_eq box8145_12_gram26_right_eq box8145_12_gram27_checked box8145_12_gram28_checked

def box8145_12_gram22 : Tree 12 := .split 3 0x74b8b465a265 1 5 (103899361910063) box8145_12_gram23 box8145_12_gram26
private theorem box8145_12_gram22_checked : box8145_12_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram22_run box8145_12_gram22_left_eq box8145_12_gram22_right_eq box8145_12_gram23_checked box8145_12_gram26_checked

def box8145_12_gram20 : Tree 12 := .split 0 0x0 5 6 (66040247301048) box8145_12_gram21 box8145_12_gram22
private theorem box8145_12_gram20_checked : box8145_12_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram20_run box8145_12_gram20_left_eq box8145_12_gram20_right_eq box8145_12_gram21_checked box8145_12_gram22_checked

private def box8145_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram19_right.bind (run row8145Orientation.signs 32 0xa39797a3a392a398938793a29321a387834291429341432121304310321021848192213032102184819291422130321021848192213032102184819282a9925482549154))).map Grid.toRows)
private def box8145_12_gram29_run0 : Option (Grid 12) := box8145_12_gram29_run0Rows.map Grid.ofRows
private theorem box8145_12_gram29_run0_eq : (box8145_12_gram19_right.bind (run row8145Orientation.signs 32 0xa39797a3a392a398938793a29321a387834291429341432121304310321021848192213032102184819291422130321021848192213032102184819282a9925482549154)) = box8145_12_gram29_run0 := by decide +kernel

private def box8145_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram29_run0.bind (run row8145Orientation.signs 2 0xa39797a3))).map Grid.toRows)
private def box8145_12_gram29_run32 : Option (Grid 12) := box8145_12_gram29_run32Rows.map Grid.ofRows
private theorem box8145_12_gram29_run32_eq : (box8145_12_gram29_run0.bind (run row8145Orientation.signs 2 0xa39797a3)) = box8145_12_gram29_run32 := by decide +kernel

private theorem box8145_12_gram29_run : box8145_12_gram19_right.bind (run row8145Orientation.signs 34 0xa39797a3a392a398938793a29321a387834291429341432121304310321021848192213032102184819291422130321021848192213032102184819282a9925482549154) = box8145_12_gram29_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0xa39797a3a392a398938793a29321a387834291429341432121304310321021848192213032102184819291422130321021848192213032102184819282a9925482549154 box8145_12_gram29_run0_eq (box8145_12_gram29_run32_eq)

def box8145_12_gram29 : Tree 12 := .close 34 0xa39797a3a392a398938793a29321a387834291429341432121304310321021848192213032102184819291422130321021848192213032102184819282a9925482549154
private theorem box8145_12_gram29_checked : box8145_12_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram19_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram29_run (by decide +kernel)

def box8145_12_gram19 : Tree 12 := .split 0 0x0 4 5 (66668470844697) box8145_12_gram20 box8145_12_gram29
private theorem box8145_12_gram19_checked : box8145_12_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram18_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram19_run box8145_12_gram19_left_eq box8145_12_gram19_right_eq box8145_12_gram20_checked box8145_12_gram29_checked

private def box8145_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram18_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_12_gram30_run0 : Option (Grid 12) := box8145_12_gram30_run0Rows.map Grid.ofRows
private theorem box8145_12_gram30_run0_eq : (box8145_12_gram18_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_12_gram30_run0 := by decide +kernel

private theorem box8145_12_gram30_run : box8145_12_gram18_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_12_gram30_run0 :=
  box8145_12_gram30_run0_eq

private def box8145_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram30_run0 0 0 4 5 (66668470844697) false).map Grid.toRows)
private def box8145_12_gram30_left : Option (Grid 12) := box8145_12_gram30_leftRows.map Grid.ofRows
private theorem box8145_12_gram30_left_eq : splitChild? row8145Orientation.signs box8145_12_gram30_run0 0 0 4 5 (66668470844697) false = box8145_12_gram30_left := by decide +kernel

private def box8145_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram30_run0 0 0 4 5 (66668470844697) true).map Grid.toRows)
private def box8145_12_gram30_right : Option (Grid 12) := box8145_12_gram30_rightRows.map Grid.ofRows
private theorem box8145_12_gram30_right_eq : splitChild? row8145Orientation.signs box8145_12_gram30_run0 0 0 4 5 (66668470844697) true = box8145_12_gram30_right := by decide +kernel

private def box8145_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram30_left.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_12_gram31_run0 : Option (Grid 12) := box8145_12_gram31_run0Rows.map Grid.ofRows
private theorem box8145_12_gram31_run0_eq : (box8145_12_gram30_left.bind (run row8145Orientation.signs 1 0x5041)) = box8145_12_gram31_run0 := by decide +kernel

private theorem box8145_12_gram31_run : box8145_12_gram30_left.bind (run row8145Orientation.signs 1 0x5041) = box8145_12_gram31_run0 :=
  box8145_12_gram31_run0_eq

private def box8145_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram31_run0 0 0 5 6 (66040247301048) false).map Grid.toRows)
private def box8145_12_gram31_left : Option (Grid 12) := box8145_12_gram31_leftRows.map Grid.ofRows
private theorem box8145_12_gram31_left_eq : splitChild? row8145Orientation.signs box8145_12_gram31_run0 0 0 5 6 (66040247301048) false = box8145_12_gram31_left := by decide +kernel

private def box8145_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram31_run0 0 0 5 6 (66040247301048) true).map Grid.toRows)
private def box8145_12_gram31_right : Option (Grid 12) := box8145_12_gram31_rightRows.map Grid.ofRows
private theorem box8145_12_gram31_right_eq : splitChild? row8145Orientation.signs box8145_12_gram31_run0 0 0 5 6 (66040247301048) true = box8145_12_gram31_right := by decide +kernel

private def box8145_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram31_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_12_gram32_run0 : Option (Grid 12) := box8145_12_gram32_run0Rows.map Grid.ofRows
private theorem box8145_12_gram32_run0_eq : (box8145_12_gram31_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_12_gram32_run0 := by decide +kernel

private theorem box8145_12_gram32_run : box8145_12_gram31_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_12_gram32_run0 :=
  box8145_12_gram32_run0_eq

def box8145_12_gram32 : Tree 12 := .close 2 0xa652a265
private theorem box8145_12_gram32_checked : box8145_12_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram32_run (by decide +kernel)

private theorem box8145_12_gram33_run : box8145_12_gram31_right.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram31_right :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram31_right

private def box8145_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram31_right 0 0 1 5 (173693487255781) false).map Grid.toRows)
private def box8145_12_gram33_left : Option (Grid 12) := box8145_12_gram33_leftRows.map Grid.ofRows
private theorem box8145_12_gram33_left_eq : splitChild? row8145Orientation.signs box8145_12_gram31_right 0 0 1 5 (173693487255781) false = box8145_12_gram33_left := by decide +kernel

private def box8145_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram31_right 0 0 1 5 (173693487255781) true).map Grid.toRows)
private def box8145_12_gram33_right : Option (Grid 12) := box8145_12_gram33_rightRows.map Grid.ofRows
private theorem box8145_12_gram33_right_eq : splitChild? row8145Orientation.signs box8145_12_gram31_right 0 0 1 5 (173693487255781) true = box8145_12_gram33_right := by decide +kernel

private def box8145_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram33_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051))).map Grid.toRows)
private def box8145_12_gram34_run0 : Option (Grid 12) := box8145_12_gram34_run0Rows.map Grid.ofRows
private theorem box8145_12_gram34_run0_eq : (box8145_12_gram33_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051)) = box8145_12_gram34_run0 := by decide +kernel

private theorem box8145_12_gram34_run : box8145_12_gram33_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051) = box8145_12_gram34_run0 :=
  box8145_12_gram34_run0_eq

def box8145_12_gram34 : Tree 12 := .close 7 0x5410405250424051504150424051
private theorem box8145_12_gram34_checked : box8145_12_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram33_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram34_run (by decide +kernel)

private def box8145_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram33_right.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_12_gram35_run0 : Option (Grid 12) := box8145_12_gram35_run0Rows.map Grid.ofRows
private theorem box8145_12_gram35_run0_eq : (box8145_12_gram33_right.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_12_gram35_run0 := by decide +kernel

private theorem box8145_12_gram35_run : box8145_12_gram33_right.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_12_gram35_run0 :=
  box8145_12_gram35_run0_eq

def box8145_12_gram35 : Tree 12 := .close 3 0x541040525041
private theorem box8145_12_gram35_checked : box8145_12_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram35_run (by decide +kernel)

def box8145_12_gram33 : Tree 12 := .split 0 0x0 1 5 (173693487255781) box8145_12_gram34 box8145_12_gram35
private theorem box8145_12_gram33_checked : box8145_12_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram33_run box8145_12_gram33_left_eq box8145_12_gram33_right_eq box8145_12_gram34_checked box8145_12_gram35_checked

def box8145_12_gram31 : Tree 12 := .split 1 0x5041 5 6 (66040247301048) box8145_12_gram32 box8145_12_gram33
private theorem box8145_12_gram31_checked : box8145_12_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram31_run box8145_12_gram31_left_eq box8145_12_gram31_right_eq box8145_12_gram32_checked box8145_12_gram33_checked

private def box8145_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram30_right.bind (run row8145Orientation.signs 2 0x92548254))).map Grid.toRows)
private def box8145_12_gram36_run0 : Option (Grid 12) := box8145_12_gram36_run0Rows.map Grid.ofRows
private theorem box8145_12_gram36_run0_eq : (box8145_12_gram30_right.bind (run row8145Orientation.signs 2 0x92548254)) = box8145_12_gram36_run0 := by decide +kernel

private theorem box8145_12_gram36_run : box8145_12_gram30_right.bind (run row8145Orientation.signs 2 0x92548254) = box8145_12_gram36_run0 :=
  box8145_12_gram36_run0_eq

private def box8145_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram36_run0 0 0 5 6 (66040247301048) false).map Grid.toRows)
private def box8145_12_gram36_left : Option (Grid 12) := box8145_12_gram36_leftRows.map Grid.ofRows
private theorem box8145_12_gram36_left_eq : splitChild? row8145Orientation.signs box8145_12_gram36_run0 0 0 5 6 (66040247301048) false = box8145_12_gram36_left := by decide +kernel

private def box8145_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram36_run0 0 0 5 6 (66040247301048) true).map Grid.toRows)
private def box8145_12_gram36_right : Option (Grid 12) := box8145_12_gram36_rightRows.map Grid.ofRows
private theorem box8145_12_gram36_right_eq : splitChild? row8145Orientation.signs box8145_12_gram36_run0 0 0 5 6 (66040247301048) true = box8145_12_gram36_right := by decide +kernel

private def box8145_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram36_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_12_gram37_run0 : Option (Grid 12) := box8145_12_gram37_run0Rows.map Grid.ofRows
private theorem box8145_12_gram37_run0_eq : (box8145_12_gram36_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_12_gram37_run0 := by decide +kernel

private theorem box8145_12_gram37_run : box8145_12_gram36_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_12_gram37_run0 :=
  box8145_12_gram37_run0_eq

def box8145_12_gram37 : Tree 12 := .close 2 0xa652a265
private theorem box8145_12_gram37_checked : box8145_12_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram36_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram37_run (by decide +kernel)

private def box8145_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram36_right.bind (run row8145Orientation.signs 5 0x82a996b8a4b8b4658654))).map Grid.toRows)
private def box8145_12_gram38_run0 : Option (Grid 12) := box8145_12_gram38_run0Rows.map Grid.ofRows
private theorem box8145_12_gram38_run0_eq : (box8145_12_gram36_right.bind (run row8145Orientation.signs 5 0x82a996b8a4b8b4658654)) = box8145_12_gram38_run0 := by decide +kernel

private theorem box8145_12_gram38_run : box8145_12_gram36_right.bind (run row8145Orientation.signs 5 0x82a996b8a4b8b4658654) = box8145_12_gram38_run0 :=
  box8145_12_gram38_run0_eq

private def box8145_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram38_run0 0 0 1 5 (173693487255781) false).map Grid.toRows)
private def box8145_12_gram38_left : Option (Grid 12) := box8145_12_gram38_leftRows.map Grid.ofRows
private theorem box8145_12_gram38_left_eq : splitChild? row8145Orientation.signs box8145_12_gram38_run0 0 0 1 5 (173693487255781) false = box8145_12_gram38_left := by decide +kernel

private def box8145_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram38_run0 0 0 1 5 (173693487255781) true).map Grid.toRows)
private def box8145_12_gram38_right : Option (Grid 12) := box8145_12_gram38_rightRows.map Grid.ofRows
private theorem box8145_12_gram38_right_eq : splitChild? row8145Orientation.signs box8145_12_gram38_run0 0 0 1 5 (173693487255781) true = box8145_12_gram38_right := by decide +kernel

private def box8145_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram38_left.bind (run row8145Orientation.signs 4 0x9341214043104051))).map Grid.toRows)
private def box8145_12_gram39_run0 : Option (Grid 12) := box8145_12_gram39_run0Rows.map Grid.ofRows
private theorem box8145_12_gram39_run0_eq : (box8145_12_gram38_left.bind (run row8145Orientation.signs 4 0x9341214043104051)) = box8145_12_gram39_run0 := by decide +kernel

private theorem box8145_12_gram39_run : box8145_12_gram38_left.bind (run row8145Orientation.signs 4 0x9341214043104051) = box8145_12_gram39_run0 :=
  box8145_12_gram39_run0_eq

private def box8145_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram39_run0 0 0 4 5 (86708625524817) false).map Grid.toRows)
private def box8145_12_gram39_left : Option (Grid 12) := box8145_12_gram39_leftRows.map Grid.ofRows
private theorem box8145_12_gram39_left_eq : splitChild? row8145Orientation.signs box8145_12_gram39_run0 0 0 4 5 (86708625524817) false = box8145_12_gram39_left := by decide +kernel

private def box8145_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram39_run0 0 0 4 5 (86708625524817) true).map Grid.toRows)
private def box8145_12_gram39_right : Option (Grid 12) := box8145_12_gram39_rightRows.map Grid.ofRows
private theorem box8145_12_gram39_right_eq : splitChild? row8145Orientation.signs box8145_12_gram39_run0 0 0 4 5 (86708625524817) true = box8145_12_gram39_right := by decide +kernel

private def box8145_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram39_left.bind (run row8145Orientation.signs 17 0xa39893a7a397a387a3929382a3628342932121306320321082a99254915421546052))).map Grid.toRows)
private def box8145_12_gram40_run0 : Option (Grid 12) := box8145_12_gram40_run0Rows.map Grid.ofRows
private theorem box8145_12_gram40_run0_eq : (box8145_12_gram39_left.bind (run row8145Orientation.signs 17 0xa39893a7a397a387a3929382a3628342932121306320321082a99254915421546052)) = box8145_12_gram40_run0 := by decide +kernel

private theorem box8145_12_gram40_run : box8145_12_gram39_left.bind (run row8145Orientation.signs 17 0xa39893a7a397a387a3929382a3628342932121306320321082a99254915421546052) = box8145_12_gram40_run0 :=
  box8145_12_gram40_run0_eq

def box8145_12_gram40 : Tree 12 := .close 17 0xa39893a7a397a387a3929382a3628342932121306320321082a99254915421546052
private theorem box8145_12_gram40_checked : box8145_12_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram39_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram40_run (by decide +kernel)

private def box8145_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram39_right.bind (run row8145Orientation.signs 32 0x32103298938782a621a6a1b5b594b194618498649254a1928192a1528342932121304310321086b982a9a9b897b896b8b4a842a6b465b864986496548654925491542154a4524051))).map Grid.toRows)
private def box8145_12_gram41_run0 : Option (Grid 12) := box8145_12_gram41_run0Rows.map Grid.ofRows
private theorem box8145_12_gram41_run0_eq : (box8145_12_gram39_right.bind (run row8145Orientation.signs 32 0x32103298938782a621a6a1b5b594b194618498649254a1928192a1528342932121304310321086b982a9a9b897b896b8b4a842a6b465b864986496548654925491542154a4524051)) = box8145_12_gram41_run0 := by decide +kernel

private def box8145_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram41_run0.bind (run row8145Orientation.signs 4 0x32103298938782a6))).map Grid.toRows)
private def box8145_12_gram41_run32 : Option (Grid 12) := box8145_12_gram41_run32Rows.map Grid.ofRows
private theorem box8145_12_gram41_run32_eq : (box8145_12_gram41_run0.bind (run row8145Orientation.signs 4 0x32103298938782a6)) = box8145_12_gram41_run32 := by decide +kernel

private theorem box8145_12_gram41_run : box8145_12_gram39_right.bind (run row8145Orientation.signs 36 0x32103298938782a621a6a1b5b594b194618498649254a1928192a1528342932121304310321086b982a9a9b897b896b8b4a842a6b465b864986496548654925491542154a4524051) = box8145_12_gram41_run32 :=
  run_from_eq row8145Orientation.signs 32 4 0x32103298938782a621a6a1b5b594b194618498649254a1928192a1528342932121304310321086b982a9a9b897b896b8b4a842a6b465b864986496548654925491542154a4524051 box8145_12_gram41_run0_eq (box8145_12_gram41_run32_eq)

def box8145_12_gram41 : Tree 12 := .close 36 0x32103298938782a621a6a1b5b594b194618498649254a1928192a1528342932121304310321086b982a9a9b897b896b8b4a842a6b465b864986496548654925491542154a4524051
private theorem box8145_12_gram41_checked : box8145_12_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram41_run (by decide +kernel)

def box8145_12_gram39 : Tree 12 := .split 4 0x9341214043104051 4 5 (86708625524817) box8145_12_gram40 box8145_12_gram41
private theorem box8145_12_gram39_checked : box8145_12_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram39_run box8145_12_gram39_left_eq box8145_12_gram39_right_eq box8145_12_gram40_checked box8145_12_gram41_checked

private def box8145_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram38_right.bind (run row8145Orientation.signs 21 0xa387a3628342405193415041213063204310839260524051321093415041932121304310321021959154))).map Grid.toRows)
private def box8145_12_gram42_run0 : Option (Grid 12) := box8145_12_gram42_run0Rows.map Grid.ofRows
private theorem box8145_12_gram42_run0_eq : (box8145_12_gram38_right.bind (run row8145Orientation.signs 21 0xa387a3628342405193415041213063204310839260524051321093415041932121304310321021959154)) = box8145_12_gram42_run0 := by decide +kernel

private theorem box8145_12_gram42_run : box8145_12_gram38_right.bind (run row8145Orientation.signs 21 0xa387a3628342405193415041213063204310839260524051321093415041932121304310321021959154) = box8145_12_gram42_run0 :=
  box8145_12_gram42_run0_eq

private def box8145_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram42_run0 0 0 4 5 (86708625524817) false).map Grid.toRows)
private def box8145_12_gram42_left : Option (Grid 12) := box8145_12_gram42_leftRows.map Grid.ofRows
private theorem box8145_12_gram42_left_eq : splitChild? row8145Orientation.signs box8145_12_gram42_run0 0 0 4 5 (86708625524817) false = box8145_12_gram42_left := by decide +kernel

private def box8145_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram42_run0 0 0 4 5 (86708625524817) true).map Grid.toRows)
private def box8145_12_gram42_right : Option (Grid 12) := box8145_12_gram42_rightRows.map Grid.ofRows
private theorem box8145_12_gram42_right_eq : splitChild? row8145Orientation.signs box8145_12_gram42_run0 0 0 4 5 (86708625524817) true = box8145_12_gram42_right := by decide +kernel

private def box8145_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram42_left.bind (run row8145Orientation.signs 16 0x1032326163412130631043103210619496549154215440525142504240515041))).map Grid.toRows)
private def box8145_12_gram43_run0 : Option (Grid 12) := box8145_12_gram43_run0Rows.map Grid.ofRows
private theorem box8145_12_gram43_run0_eq : (box8145_12_gram42_left.bind (run row8145Orientation.signs 16 0x1032326163412130631043103210619496549154215440525142504240515041)) = box8145_12_gram43_run0 := by decide +kernel

private theorem box8145_12_gram43_run : box8145_12_gram42_left.bind (run row8145Orientation.signs 16 0x1032326163412130631043103210619496549154215440525142504240515041) = box8145_12_gram43_run0 :=
  box8145_12_gram43_run0_eq

def box8145_12_gram43 : Tree 12 := .close 16 0x1032326163412130631043103210619496549154215440525142504240515041
private theorem box8145_12_gram43_checked : box8145_12_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram43_run (by decide +kernel)

private def box8145_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram42_right.bind (run row8145Orientation.signs 23 0xa743a3924382a4528342932143212130321082a9a9b8a7b8a4b874b842a6b465b86486549254825491542154a452))).map Grid.toRows)
private def box8145_12_gram44_run0 : Option (Grid 12) := box8145_12_gram44_run0Rows.map Grid.ofRows
private theorem box8145_12_gram44_run0_eq : (box8145_12_gram42_right.bind (run row8145Orientation.signs 23 0xa743a3924382a4528342932143212130321082a9a9b8a7b8a4b874b842a6b465b86486549254825491542154a452)) = box8145_12_gram44_run0 := by decide +kernel

private theorem box8145_12_gram44_run : box8145_12_gram42_right.bind (run row8145Orientation.signs 23 0xa743a3924382a4528342932143212130321082a9a9b8a7b8a4b874b842a6b465b86486549254825491542154a452) = box8145_12_gram44_run0 :=
  box8145_12_gram44_run0_eq

def box8145_12_gram44 : Tree 12 := .close 23 0xa743a3924382a4528342932143212130321082a9a9b8a7b8a4b874b842a6b465b86486549254825491542154a452
private theorem box8145_12_gram44_checked : box8145_12_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram44_run (by decide +kernel)

def box8145_12_gram42 : Tree 12 := .split 21 0xa387a3628342405193415041213063204310839260524051321093415041932121304310321021959154 4 5 (86708625524817) box8145_12_gram43 box8145_12_gram44
private theorem box8145_12_gram42_checked : box8145_12_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram42_run box8145_12_gram42_left_eq box8145_12_gram42_right_eq box8145_12_gram43_checked box8145_12_gram44_checked

def box8145_12_gram38 : Tree 12 := .split 5 0x82a996b8a4b8b4658654 1 5 (173693487255781) box8145_12_gram39 box8145_12_gram42
private theorem box8145_12_gram38_checked : box8145_12_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram38_run box8145_12_gram38_left_eq box8145_12_gram38_right_eq box8145_12_gram39_checked box8145_12_gram42_checked

def box8145_12_gram36 : Tree 12 := .split 2 0x92548254 5 6 (66040247301048) box8145_12_gram37 box8145_12_gram38
private theorem box8145_12_gram36_checked : box8145_12_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram36_run box8145_12_gram36_left_eq box8145_12_gram36_right_eq box8145_12_gram37_checked box8145_12_gram38_checked

def box8145_12_gram30 : Tree 12 := .split 1 0x5041 4 5 (66668470844697) box8145_12_gram31 box8145_12_gram36
private theorem box8145_12_gram30_checked : box8145_12_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram18_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram30_run box8145_12_gram30_left_eq box8145_12_gram30_right_eq box8145_12_gram31_checked box8145_12_gram36_checked

def box8145_12_gram18 : Tree 12 := .split 2 0x82a5a265 1 5 (138796424582922) box8145_12_gram19 box8145_12_gram30
private theorem box8145_12_gram18_checked : box8145_12_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram18_run box8145_12_gram18_left_eq box8145_12_gram18_right_eq box8145_12_gram19_checked box8145_12_gram30_checked

private def box8145_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram17_right.bind (run row8145Orientation.signs 7 0x96b8a4b874b8b465756486545062))).map Grid.toRows)
private def box8145_12_gram45_run0 : Option (Grid 12) := box8145_12_gram45_run0Rows.map Grid.ofRows
private theorem box8145_12_gram45_run0_eq : (box8145_12_gram17_right.bind (run row8145Orientation.signs 7 0x96b8a4b874b8b465756486545062)) = box8145_12_gram45_run0 := by decide +kernel

private theorem box8145_12_gram45_run : box8145_12_gram17_right.bind (run row8145Orientation.signs 7 0x96b8a4b874b8b465756486545062) = box8145_12_gram45_run0 :=
  box8145_12_gram45_run0_eq

private def box8145_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram45_run0 0 0 1 5 (138796424582922) false).map Grid.toRows)
private def box8145_12_gram45_left : Option (Grid 12) := box8145_12_gram45_leftRows.map Grid.ofRows
private theorem box8145_12_gram45_left_eq : splitChild? row8145Orientation.signs box8145_12_gram45_run0 0 0 1 5 (138796424582922) false = box8145_12_gram45_left := by decide +kernel

private def box8145_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram45_run0 0 0 1 5 (138796424582922) true).map Grid.toRows)
private def box8145_12_gram45_right : Option (Grid 12) := box8145_12_gram45_rightRows.map Grid.ofRows
private theorem box8145_12_gram45_right_eq : splitChild? row8145Orientation.signs box8145_12_gram45_run0 0 0 1 5 (138796424582922) true = box8145_12_gram45_right := by decide +kernel

private theorem box8145_12_gram46_run : box8145_12_gram45_left.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram45_left :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram45_left

private def box8145_12_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram45_left 0 0 5 6 (144944418934228) false).map Grid.toRows)
private def box8145_12_gram46_left : Option (Grid 12) := box8145_12_gram46_leftRows.map Grid.ofRows
private theorem box8145_12_gram46_left_eq : splitChild? row8145Orientation.signs box8145_12_gram45_left 0 0 5 6 (144944418934228) false = box8145_12_gram46_left := by decide +kernel

private def box8145_12_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram45_left 0 0 5 6 (144944418934228) true).map Grid.toRows)
private def box8145_12_gram46_right : Option (Grid 12) := box8145_12_gram46_rightRows.map Grid.ofRows
private theorem box8145_12_gram46_right_eq : splitChild? row8145Orientation.signs box8145_12_gram45_left 0 0 5 6 (144944418934228) true = box8145_12_gram46_right := by decide +kernel

private def box8145_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram46_left.bind (run row8145Orientation.signs 7 0x86b954a682a642a696a572a5a265))).map Grid.toRows)
private def box8145_12_gram47_run0 : Option (Grid 12) := box8145_12_gram47_run0Rows.map Grid.ofRows
private theorem box8145_12_gram47_run0_eq : (box8145_12_gram46_left.bind (run row8145Orientation.signs 7 0x86b954a682a642a696a572a5a265)) = box8145_12_gram47_run0 := by decide +kernel

private theorem box8145_12_gram47_run : box8145_12_gram46_left.bind (run row8145Orientation.signs 7 0x86b954a682a642a696a572a5a265) = box8145_12_gram47_run0 :=
  box8145_12_gram47_run0_eq

private def box8145_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram47_run0 0 0 1 5 (103899361910063) false).map Grid.toRows)
private def box8145_12_gram47_left : Option (Grid 12) := box8145_12_gram47_leftRows.map Grid.ofRows
private theorem box8145_12_gram47_left_eq : splitChild? row8145Orientation.signs box8145_12_gram47_run0 0 0 1 5 (103899361910063) false = box8145_12_gram47_left := by decide +kernel

private def box8145_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram47_run0 0 0 1 5 (103899361910063) true).map Grid.toRows)
private def box8145_12_gram47_right : Option (Grid 12) := box8145_12_gram47_rightRows.map Grid.ofRows
private theorem box8145_12_gram47_right_eq : splitChild? row8145Orientation.signs box8145_12_gram47_run0 0 0 1 5 (103899361910063) true = box8145_12_gram47_right := by decide +kernel

private def box8145_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram47_left.bind (run row8145Orientation.signs 20 0x7432432172302130321021a6a1847043615270314321213043103210a165816521657154a1524051))).map Grid.toRows)
private def box8145_12_gram48_run0 : Option (Grid 12) := box8145_12_gram48_run0Rows.map Grid.ofRows
private theorem box8145_12_gram48_run0_eq : (box8145_12_gram47_left.bind (run row8145Orientation.signs 20 0x7432432172302130321021a6a1847043615270314321213043103210a165816521657154a1524051)) = box8145_12_gram48_run0 := by decide +kernel

private theorem box8145_12_gram48_run : box8145_12_gram47_left.bind (run row8145Orientation.signs 20 0x7432432172302130321021a6a1847043615270314321213043103210a165816521657154a1524051) = box8145_12_gram48_run0 :=
  box8145_12_gram48_run0_eq

def box8145_12_gram48 : Tree 12 := .close 20 0x7432432172302130321021a6a1847043615270314321213043103210a165816521657154a1524051
private theorem box8145_12_gram48_checked : box8145_12_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram48_run (by decide +kernel)

private def box8145_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram47_right.bind (run row8145Orientation.signs 26 0x207372437043438283424051824143212130321021a681b5b165a165a184a152615221304310321081b5b1652165b19491546152))).map Grid.toRows)
private def box8145_12_gram49_run0 : Option (Grid 12) := box8145_12_gram49_run0Rows.map Grid.ofRows
private theorem box8145_12_gram49_run0_eq : (box8145_12_gram47_right.bind (run row8145Orientation.signs 26 0x207372437043438283424051824143212130321021a681b5b165a165a184a152615221304310321081b5b1652165b19491546152)) = box8145_12_gram49_run0 := by decide +kernel

private theorem box8145_12_gram49_run : box8145_12_gram47_right.bind (run row8145Orientation.signs 26 0x207372437043438283424051824143212130321021a681b5b165a165a184a152615221304310321081b5b1652165b19491546152) = box8145_12_gram49_run0 :=
  box8145_12_gram49_run0_eq

def box8145_12_gram49 : Tree 12 := .close 26 0x207372437043438283424051824143212130321021a681b5b165a165a184a152615221304310321081b5b1652165b19491546152
private theorem box8145_12_gram49_checked : box8145_12_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram49_run (by decide +kernel)

def box8145_12_gram47 : Tree 12 := .split 7 0x86b954a682a642a696a572a5a265 1 5 (103899361910063) box8145_12_gram48 box8145_12_gram49
private theorem box8145_12_gram47_checked : box8145_12_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram46_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram47_run box8145_12_gram47_left_eq box8145_12_gram47_right_eq box8145_12_gram48_checked box8145_12_gram49_checked

private def box8145_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram46_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_12_gram50_run0 : Option (Grid 12) := box8145_12_gram50_run0Rows.map Grid.ofRows
private theorem box8145_12_gram50_run0_eq : (box8145_12_gram46_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_12_gram50_run0 := by decide +kernel

private theorem box8145_12_gram50_run : box8145_12_gram46_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_12_gram50_run0 :=
  box8145_12_gram50_run0_eq

def box8145_12_gram50 : Tree 12 := .close 1 0x9065
private theorem box8145_12_gram50_checked : box8145_12_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram46_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram50_run (by decide +kernel)

def box8145_12_gram46 : Tree 12 := .split 0 0x0 5 6 (144944418934228) box8145_12_gram47 box8145_12_gram50
private theorem box8145_12_gram46_checked : box8145_12_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram45_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram46_run box8145_12_gram46_left_eq box8145_12_gram46_right_eq box8145_12_gram47_checked box8145_12_gram50_checked

private theorem box8145_12_gram51_run : box8145_12_gram45_right.bind (run row8145Orientation.signs 0 0x0) = box8145_12_gram45_right :=
  run_from_zero row8145Orientation.signs 0 box8145_12_gram45_right

private def box8145_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram45_right 0 0 5 6 (144944418934228) false).map Grid.toRows)
private def box8145_12_gram51_left : Option (Grid 12) := box8145_12_gram51_leftRows.map Grid.ofRows
private theorem box8145_12_gram51_left_eq : splitChild? row8145Orientation.signs box8145_12_gram45_right 0 0 5 6 (144944418934228) false = box8145_12_gram51_left := by decide +kernel

private def box8145_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram45_right 0 0 5 6 (144944418934228) true).map Grid.toRows)
private def box8145_12_gram51_right : Option (Grid 12) := box8145_12_gram51_rightRows.map Grid.ofRows
private theorem box8145_12_gram51_right_eq : splitChild? row8145Orientation.signs box8145_12_gram45_right 0 0 5 6 (144944418934228) true = box8145_12_gram51_right := by decide +kernel

private def box8145_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram51_left.bind (run row8145Orientation.signs 5 0x6052504154a642a6a265))).map Grid.toRows)
private def box8145_12_gram52_run0 : Option (Grid 12) := box8145_12_gram52_run0Rows.map Grid.ofRows
private theorem box8145_12_gram52_run0_eq : (box8145_12_gram51_left.bind (run row8145Orientation.signs 5 0x6052504154a642a6a265)) = box8145_12_gram52_run0 := by decide +kernel

private theorem box8145_12_gram52_run : box8145_12_gram51_left.bind (run row8145Orientation.signs 5 0x6052504154a642a6a265) = box8145_12_gram52_run0 :=
  box8145_12_gram52_run0_eq

private def box8145_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram52_run0 0 0 1 5 (173693487255781) false).map Grid.toRows)
private def box8145_12_gram52_left : Option (Grid 12) := box8145_12_gram52_leftRows.map Grid.ofRows
private theorem box8145_12_gram52_left_eq : splitChild? row8145Orientation.signs box8145_12_gram52_run0 0 0 1 5 (173693487255781) false = box8145_12_gram52_left := by decide +kernel

private def box8145_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_12_gram52_run0 0 0 1 5 (173693487255781) true).map Grid.toRows)
private def box8145_12_gram52_right : Option (Grid 12) := box8145_12_gram52_rightRows.map Grid.ofRows
private theorem box8145_12_gram52_right_eq : splitChild? row8145Orientation.signs box8145_12_gram52_run0 0 0 1 5 (173693487255781) true = box8145_12_gram52_right := by decide +kernel

private def box8145_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram52_left.bind (run row8145Orientation.signs 9 0x617371434361631043106320321021544051))).map Grid.toRows)
private def box8145_12_gram53_run0 : Option (Grid 12) := box8145_12_gram53_run0Rows.map Grid.ofRows
private theorem box8145_12_gram53_run0_eq : (box8145_12_gram52_left.bind (run row8145Orientation.signs 9 0x617371434361631043106320321021544051)) = box8145_12_gram53_run0 := by decide +kernel

private theorem box8145_12_gram53_run : box8145_12_gram52_left.bind (run row8145Orientation.signs 9 0x617371434361631043106320321021544051) = box8145_12_gram53_run0 :=
  box8145_12_gram53_run0_eq

def box8145_12_gram53 : Tree 12 := .close 9 0x617371434361631043106320321021544051
private theorem box8145_12_gram53_checked : box8145_12_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram52_left = true :=
  Tree.checkToFrom_close_eq box8145_12_gram53_run (by decide +kernel)

private def box8145_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram52_right.bind (run row8145Orientation.signs 5 0x541040a6a05260525041))).map Grid.toRows)
private def box8145_12_gram54_run0 : Option (Grid 12) := box8145_12_gram54_run0Rows.map Grid.ofRows
private theorem box8145_12_gram54_run0_eq : (box8145_12_gram52_right.bind (run row8145Orientation.signs 5 0x541040a6a05260525041)) = box8145_12_gram54_run0 := by decide +kernel

private theorem box8145_12_gram54_run : box8145_12_gram52_right.bind (run row8145Orientation.signs 5 0x541040a6a05260525041) = box8145_12_gram54_run0 :=
  box8145_12_gram54_run0_eq

def box8145_12_gram54 : Tree 12 := .close 5 0x541040a6a05260525041
private theorem box8145_12_gram54_checked : box8145_12_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram54_run (by decide +kernel)

def box8145_12_gram52 : Tree 12 := .split 5 0x6052504154a642a6a265 1 5 (173693487255781) box8145_12_gram53 box8145_12_gram54
private theorem box8145_12_gram52_checked : box8145_12_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram51_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram52_run box8145_12_gram52_left_eq box8145_12_gram52_right_eq box8145_12_gram53_checked box8145_12_gram54_checked

private def box8145_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram51_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_12_gram55_run0 : Option (Grid 12) := box8145_12_gram55_run0Rows.map Grid.ofRows
private theorem box8145_12_gram55_run0_eq : (box8145_12_gram51_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_12_gram55_run0 := by decide +kernel

private theorem box8145_12_gram55_run : box8145_12_gram51_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_12_gram55_run0 :=
  box8145_12_gram55_run0_eq

def box8145_12_gram55 : Tree 12 := .close 1 0x9065
private theorem box8145_12_gram55_checked : box8145_12_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram55_run (by decide +kernel)

def box8145_12_gram51 : Tree 12 := .split 0 0x0 5 6 (144944418934228) box8145_12_gram52 box8145_12_gram55
private theorem box8145_12_gram51_checked : box8145_12_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram45_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram51_run box8145_12_gram51_left_eq box8145_12_gram51_right_eq box8145_12_gram52_checked box8145_12_gram55_checked

def box8145_12_gram45 : Tree 12 := .split 7 0x96b8a4b874b8b465756486545062 1 5 (138796424582922) box8145_12_gram46 box8145_12_gram51
private theorem box8145_12_gram45_checked : box8145_12_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram45_run box8145_12_gram45_left_eq box8145_12_gram45_right_eq box8145_12_gram46_checked box8145_12_gram51_checked

def box8145_12_gram17 : Tree 12 := .split 0 0x0 5 6 (105492333117638) box8145_12_gram18 box8145_12_gram45
private theorem box8145_12_gram17_checked : box8145_12_gram17.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box8145_12_gram17_run box8145_12_gram17_left_eq box8145_12_gram17_right_eq box8145_12_gram18_checked box8145_12_gram45_checked

private def box8145_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_12_gram16_right.bind (run row8145Orientation.signs 17 0x52a882a5a2858254854282a982a598649654a254925454b996b8a4b84295b4658654))).map Grid.toRows)
private def box8145_12_gram56_run0 : Option (Grid 12) := box8145_12_gram56_run0Rows.map Grid.ofRows
private theorem box8145_12_gram56_run0_eq : (box8145_12_gram16_right.bind (run row8145Orientation.signs 17 0x52a882a5a2858254854282a982a598649654a254925454b996b8a4b84295b4658654)) = box8145_12_gram56_run0 := by decide +kernel

private theorem box8145_12_gram56_run : box8145_12_gram16_right.bind (run row8145Orientation.signs 17 0x52a882a5a2858254854282a982a598649654a254925454b996b8a4b84295b4658654) = box8145_12_gram56_run0 :=
  box8145_12_gram56_run0_eq

def box8145_12_gram56 : Tree 12 := .close 17 0x52a882a5a2858254854282a982a598649654a254925454b996b8a4b84295b4658654
private theorem box8145_12_gram56_checked : box8145_12_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram16_right = true :=
  Tree.checkToFrom_close_eq box8145_12_gram56_run (by decide +kernel)

def box8145_12_gram16 : Tree 12 := .split 0 0x0 4 5 (106748780204937) box8145_12_gram17 box8145_12_gram56
theorem box8145_12_gram16_checked : box8145_12_gram16.checkToFrom row8145Orientation.signs (fun _ => false) box8145_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_12_gram16_run box8145_12_gram16_left_eq box8145_12_gram16_right_eq box8145_12_gram17_checked box8145_12_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
