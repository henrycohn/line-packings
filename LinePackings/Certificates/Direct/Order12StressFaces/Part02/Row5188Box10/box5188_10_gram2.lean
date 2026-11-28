module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box10.Bounds

/-! # Gram checks for row 5188 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5188_10_gram2_run : box5188_10_gram1_left.bind (run row5188Orientation.signs 0 0x0) = box5188_10_gram1_left :=
  run_from_zero row5188Orientation.signs 0 box5188_10_gram1_left

private def box5188_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram1_left 0 0 2 9 (69685450903131) false).map Grid.toRows)
private def box5188_10_gram2_left : Option (Grid 12) := box5188_10_gram2_leftRows.map Grid.ofRows
private theorem box5188_10_gram2_left_eq : splitChild? row5188Orientation.signs box5188_10_gram1_left 0 0 2 9 (69685450903131) false = box5188_10_gram2_left := by decide +kernel

private def box5188_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram1_left 0 0 2 9 (69685450903131) true).map Grid.toRows)
private def box5188_10_gram2_right : Option (Grid 12) := box5188_10_gram2_rightRows.map Grid.ofRows
private theorem box5188_10_gram2_right_eq : splitChild? row5188Orientation.signs box5188_10_gram1_left 0 0 2 9 (69685450903131) true = box5188_10_gram2_right := by decide +kernel

private def box5188_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram2_left.bind (run row5188Orientation.signs 1 0x7295))).map Grid.toRows)
private def box5188_10_gram3_run0 : Option (Grid 12) := box5188_10_gram3_run0Rows.map Grid.ofRows
private theorem box5188_10_gram3_run0_eq : (box5188_10_gram2_left.bind (run row5188Orientation.signs 1 0x7295)) = box5188_10_gram3_run0 := by decide +kernel

private theorem box5188_10_gram3_run : box5188_10_gram2_left.bind (run row5188Orientation.signs 1 0x7295) = box5188_10_gram3_run0 :=
  box5188_10_gram3_run0_eq

private def box5188_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram3_run0 0 0 3 9 (-149658306253277) false).map Grid.toRows)
private def box5188_10_gram3_left : Option (Grid 12) := box5188_10_gram3_leftRows.map Grid.ofRows
private theorem box5188_10_gram3_left_eq : splitChild? row5188Orientation.signs box5188_10_gram3_run0 0 0 3 9 (-149658306253277) false = box5188_10_gram3_left := by decide +kernel

private def box5188_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram3_run0 0 0 3 9 (-149658306253277) true).map Grid.toRows)
private def box5188_10_gram3_right : Option (Grid 12) := box5188_10_gram3_rightRows.map Grid.ofRows
private theorem box5188_10_gram3_right_eq : splitChild? row5188Orientation.signs box5188_10_gram3_run0 0 0 3 9 (-149658306253277) true = box5188_10_gram3_right := by decide +kernel

private def box5188_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram3_left.bind (run row5188Orientation.signs 8 0x3261617371637693429371436592963140319621932143979132))).map Grid.toRows)
private def box5188_10_gram4_run0 : Option (Grid 12) := box5188_10_gram4_run0Rows.map Grid.ofRows
private theorem box5188_10_gram4_run0_eq : (box5188_10_gram3_left.bind (run row5188Orientation.signs 8 0x3261617371637693429371436592963140319621932143979132)) = box5188_10_gram4_run0 := by decide +kernel

private def box5188_10_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram4_run0.bind (run row5188Orientation.signs 5 0x32616173716376934293))).map Grid.toRows)
private def box5188_10_gram4_run8 : Option (Grid 12) := box5188_10_gram4_run8Rows.map Grid.ofRows
private theorem box5188_10_gram4_run8_eq : (box5188_10_gram4_run0.bind (run row5188Orientation.signs 5 0x32616173716376934293)) = box5188_10_gram4_run8 := by decide +kernel

private theorem box5188_10_gram4_run : box5188_10_gram3_left.bind (run row5188Orientation.signs 13 0x3261617371637693429371436592963140319621932143979132) = box5188_10_gram4_run8 :=
  run_from_eq row5188Orientation.signs 8 5 0x3261617371637693429371436592963140319621932143979132 box5188_10_gram4_run0_eq (box5188_10_gram4_run8_eq)

private def box5188_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram4_run8 0 0 2 3 (84408560531897) false).map Grid.toRows)
private def box5188_10_gram4_left : Option (Grid 12) := box5188_10_gram4_leftRows.map Grid.ofRows
private theorem box5188_10_gram4_left_eq : splitChild? row5188Orientation.signs box5188_10_gram4_run8 0 0 2 3 (84408560531897) false = box5188_10_gram4_left := by decide +kernel

private def box5188_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram4_run8 0 0 2 3 (84408560531897) true).map Grid.toRows)
private def box5188_10_gram4_right : Option (Grid 12) := box5188_10_gram4_rightRows.map Grid.ofRows
private theorem box5188_10_gram4_right_eq : splitChild? row5188Orientation.signs box5188_10_gram4_run8 0 0 2 3 (84408560531897) true = box5188_10_gram4_right := by decide +kernel

private def box5188_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram4_left.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b396729342932163519250629132603232617231403196219321432121304210))).map Grid.toRows)
private def box5188_10_gram5_run0 : Option (Grid 12) := box5188_10_gram5_run0Rows.map Grid.ofRows
private theorem box5188_10_gram5_run0_eq : (box5188_10_gram4_left.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b396729342932163519250629132603232617231403196219321432121304210)) = box5188_10_gram5_run0 := by decide +kernel

private def box5188_10_gram5_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run0.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b3967293429321635192506291326032))).map Grid.toRows)
private def box5188_10_gram5_run8 : Option (Grid 12) := box5188_10_gram5_run8Rows.map Grid.ofRows
private theorem box5188_10_gram5_run8_eq : (box5188_10_gram5_run0.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b3967293429321635192506291326032)) = box5188_10_gram5_run8 := by decide +kernel

private def box5188_10_gram5_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run8.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297))).map Grid.toRows)
private def box5188_10_gram5_run16 : Option (Grid 12) := box5188_10_gram5_run16Rows.map Grid.ofRows
private theorem box5188_10_gram5_run16_eq : (box5188_10_gram5_run8.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297)) = box5188_10_gram5_run16 := by decide +kernel

private def box5188_10_gram5_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run16.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b063506291326132603296314031962165219321))).map Grid.toRows)
private def box5188_10_gram5_run24 : Option (Grid 12) := box5188_10_gram5_run24Rows.map Grid.ofRows
private theorem box5188_10_gram5_run24_eq : (box5188_10_gram5_run16.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b063506291326132603296314031962165219321)) = box5188_10_gram5_run24 := by decide +kernel

private def box5188_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run24.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b0635062))).map Grid.toRows)
private def box5188_10_gram5_run32 : Option (Grid 12) := box5188_10_gram5_run32Rows.map Grid.ofRows
private theorem box5188_10_gram5_run32_eq : (box5188_10_gram5_run24.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b0635062)) = box5188_10_gram5_run32 := by decide +kernel

private def box5188_10_gram5_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run32.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396))).map Grid.toRows)
private def box5188_10_gram5_run40 : Option (Grid 12) := box5188_10_gram5_run40Rows.map Grid.ofRows
private theorem box5188_10_gram5_run40_eq : (box5188_10_gram5_run32.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396)) = box5188_10_gram5_run40 := by decide +kernel

private def box5188_10_gram5_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run40.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b432603240324031))).map Grid.toRows)
private def box5188_10_gram5_run48 : Option (Grid 12) := box5188_10_gram5_run48Rows.map Grid.ofRows
private theorem box5188_10_gram5_run48_eq : (box5188_10_gram5_run40.bind (run row5188Orientation.signs 8 0x20b6b076b265b294b09442939063924390439342b432603240324031)) = box5188_10_gram5_run48 := by decide +kernel

private def box5188_10_gram5_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram5_run48.bind (run row5188Orientation.signs 6 0x20b6b076b265b294b0944293))).map Grid.toRows)
private def box5188_10_gram5_run56 : Option (Grid 12) := box5188_10_gram5_run56Rows.map Grid.ofRows
private theorem box5188_10_gram5_run56_eq : (box5188_10_gram5_run48.bind (run row5188Orientation.signs 6 0x20b6b076b265b294b0944293)) = box5188_10_gram5_run56 := by decide +kernel

private theorem box5188_10_gram5_run : box5188_10_gram4_left.bind (run row5188Orientation.signs 62 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b396729342932163519250629132603232617231403196219321432121304210) = box5188_10_gram5_run56 :=
  run_from_eq row5188Orientation.signs 8 54 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b396729342932163519250629132603232617231403196219321432121304210 box5188_10_gram5_run0_eq (run_from_eq row5188Orientation.signs 8 46 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b3967293429321635192506291326032 box5188_10_gram5_run8_eq (run_from_eq row5188Orientation.signs 8 38 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297 box5188_10_gram5_run16_eq (run_from_eq row5188Orientation.signs 8 30 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b063506291326132603296314031962165219321 box5188_10_gram5_run24_eq (run_from_eq row5188Orientation.signs 8 22 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b0635062 box5188_10_gram5_run32_eq (run_from_eq row5188Orientation.signs 8 14 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396 box5188_10_gram5_run40_eq (run_from_eq row5188Orientation.signs 8 6 0x20b6b076b265b294b09442939063924390439342b432603240324031 box5188_10_gram5_run48_eq (box5188_10_gram5_run56_eq)))))))

def box5188_10_gram5 : Tree 12 := .close 62 0x20b6b076b265b294b09442939063924390439342b4326032403240319621652143214230213051203297b396b265b7937693729342935193b06350629132613260329631403196216521932143216130213051204210b39753973297b396729342932163519250629132603232617231403196219321432121304210
private theorem box5188_10_gram5_checked : box5188_10_gram5.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram5_run (by decide +kernel)

private def box5188_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293))).map Grid.toRows)
private def box5188_10_gram6_run0 : Option (Grid 12) := box5188_10_gram6_run0Rows.map Grid.ofRows
private theorem box5188_10_gram6_run0_eq : (box5188_10_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293)) = box5188_10_gram6_run0 := by decide +kernel

private theorem box5188_10_gram6_run : box5188_10_gram4_right.bind (run row5188Orientation.signs 3 0x324121304293) = box5188_10_gram6_run0 :=
  box5188_10_gram6_run0_eq

def box5188_10_gram6 : Tree 12 := .close 3 0x324121304293
private theorem box5188_10_gram6_checked : box5188_10_gram6.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram6_run (by decide +kernel)

def box5188_10_gram4 : Tree 12 := .split 13 0x3261617371637693429371436592963140319621932143979132 2 3 (84408560531897) box5188_10_gram5 box5188_10_gram6
private theorem box5188_10_gram4_checked : box5188_10_gram4.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram3_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram4_run box5188_10_gram4_left_eq box5188_10_gram4_right_eq box5188_10_gram5_checked box5188_10_gram6_checked

private theorem box5188_10_gram7_run : box5188_10_gram3_right.bind (run row5188Orientation.signs 0 0x0) = box5188_10_gram3_right :=
  run_from_zero row5188Orientation.signs 0 box5188_10_gram3_right

private def box5188_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram3_right 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5188_10_gram7_left : Option (Grid 12) := box5188_10_gram7_leftRows.map Grid.ofRows
private theorem box5188_10_gram7_left_eq : splitChild? row5188Orientation.signs box5188_10_gram3_right 0 0 2 3 (84284520455914) false = box5188_10_gram7_left := by decide +kernel

private def box5188_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram3_right 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5188_10_gram7_right : Option (Grid 12) := box5188_10_gram7_rightRows.map Grid.ofRows
private theorem box5188_10_gram7_right_eq : splitChild? row5188Orientation.signs box5188_10_gram3_right 0 0 2 3 (84284520455914) true = box5188_10_gram7_right := by decide +kernel

private def box5188_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram7_left.bind (run row5188Orientation.signs 8 0x536265215120729321635192506260327230))).map Grid.toRows)
private def box5188_10_gram8_run0 : Option (Grid 12) := box5188_10_gram8_run0Rows.map Grid.ofRows
private theorem box5188_10_gram8_run0_eq : (box5188_10_gram7_left.bind (run row5188Orientation.signs 8 0x536265215120729321635192506260327230)) = box5188_10_gram8_run0 := by decide +kernel

private def box5188_10_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram8_run0.bind (run row5188Orientation.signs 1 0x5362))).map Grid.toRows)
private def box5188_10_gram8_run8 : Option (Grid 12) := box5188_10_gram8_run8Rows.map Grid.ofRows
private theorem box5188_10_gram8_run8_eq : (box5188_10_gram8_run0.bind (run row5188Orientation.signs 1 0x5362)) = box5188_10_gram8_run8 := by decide +kernel

private theorem box5188_10_gram8_run : box5188_10_gram7_left.bind (run row5188Orientation.signs 9 0x536265215120729321635192506260327230) = box5188_10_gram8_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x536265215120729321635192506260327230 box5188_10_gram8_run0_eq (box5188_10_gram8_run8_eq)

private def box5188_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram8_run8 0 0 2 9 (47045584883690) false).map Grid.toRows)
private def box5188_10_gram8_left : Option (Grid 12) := box5188_10_gram8_leftRows.map Grid.ofRows
private theorem box5188_10_gram8_left_eq : splitChild? row5188Orientation.signs box5188_10_gram8_run8 0 0 2 9 (47045584883690) false = box5188_10_gram8_left := by decide +kernel

private def box5188_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram8_run8 0 0 2 9 (47045584883690) true).map Grid.toRows)
private def box5188_10_gram8_right : Option (Grid 12) := box5188_10_gram8_rightRows.map Grid.ofRows
private theorem box5188_10_gram8_right_eq : splitChild? row5188Orientation.signs box5188_10_gram8_run8 0 0 2 9 (47045584883690) true = box5188_10_gram8_right := by decide +kernel

private def box5188_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram8_left.bind (run row5188Orientation.signs 8 0x106361525132213053973297729575925192))).map Grid.toRows)
private def box5188_10_gram9_run0 : Option (Grid 12) := box5188_10_gram9_run0Rows.map Grid.ofRows
private theorem box5188_10_gram9_run0_eq : (box5188_10_gram8_left.bind (run row5188Orientation.signs 8 0x106361525132213053973297729575925192)) = box5188_10_gram9_run0 := by decide +kernel

private def box5188_10_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram9_run0.bind (run row5188Orientation.signs 1 0x1063))).map Grid.toRows)
private def box5188_10_gram9_run8 : Option (Grid 12) := box5188_10_gram9_run8Rows.map Grid.ofRows
private theorem box5188_10_gram9_run8_eq : (box5188_10_gram9_run0.bind (run row5188Orientation.signs 1 0x1063)) = box5188_10_gram9_run8 := by decide +kernel

private theorem box5188_10_gram9_run : box5188_10_gram8_left.bind (run row5188Orientation.signs 9 0x106361525132213053973297729575925192) = box5188_10_gram9_run8 :=
  run_from_eq row5188Orientation.signs 8 1 0x106361525132213053973297729575925192 box5188_10_gram9_run0_eq (box5188_10_gram9_run8_eq)

def box5188_10_gram9 : Tree 12 := .close 9 0x106361525132213053973297729575925192
private theorem box5188_10_gram9_checked : box5188_10_gram9.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram8_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram9_run (by decide +kernel)

private def box5188_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram8_right.bind (run row5188Orientation.signs 2 0x32977295))).map Grid.toRows)
private def box5188_10_gram10_run0 : Option (Grid 12) := box5188_10_gram10_run0Rows.map Grid.ofRows
private theorem box5188_10_gram10_run0_eq : (box5188_10_gram8_right.bind (run row5188Orientation.signs 2 0x32977295)) = box5188_10_gram10_run0 := by decide +kernel

private theorem box5188_10_gram10_run : box5188_10_gram8_right.bind (run row5188Orientation.signs 2 0x32977295) = box5188_10_gram10_run0 :=
  box5188_10_gram10_run0_eq

def box5188_10_gram10 : Tree 12 := .close 2 0x32977295
private theorem box5188_10_gram10_checked : box5188_10_gram10.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram8_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram10_run (by decide +kernel)

def box5188_10_gram8 : Tree 12 := .split 9 0x536265215120729321635192506260327230 2 9 (47045584883690) box5188_10_gram9 box5188_10_gram10
private theorem box5188_10_gram8_checked : box5188_10_gram8.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram8_run box5188_10_gram8_left_eq box5188_10_gram8_right_eq box5188_10_gram9_checked box5188_10_gram10_checked

private def box5188_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram7_right.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031962175216521432142305120729371437192519250629132603272614031432140217230213042103210769342932130))).map Grid.toRows)
private def box5188_10_gram11_run0 : Option (Grid 12) := box5188_10_gram11_run0Rows.map Grid.ofRows
private theorem box5188_10_gram11_run0_eq : (box5188_10_gram7_right.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031962175216521432142305120729371437192519250629132603272614031432140217230213042103210769342932130)) = box5188_10_gram11_run0 := by decide +kernel

private def box5188_10_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram11_run0.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b396536240319621752165214321423051207293714371925192506291326032726140314321))).map Grid.toRows)
private def box5188_10_gram11_run8 : Option (Grid 12) := box5188_10_gram11_run8Rows.map Grid.ofRows
private theorem box5188_10_gram11_run8_eq : (box5188_10_gram11_run0.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b396536240319621752165214321423051207293714371925192506291326032726140314321)) = box5188_10_gram11_run8 := by decide +kernel

private def box5188_10_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram11_run8.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b3965362403196217521652143214230512072937143))).map Grid.toRows)
private def box5188_10_gram11_run16 : Option (Grid 12) := box5188_10_gram11_run16Rows.map Grid.ofRows
private theorem box5188_10_gram11_run16_eq : (box5188_10_gram11_run8.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b3965362403196217521652143214230512072937143)) = box5188_10_gram11_run16 := by decide +kernel

private def box5188_10_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram11_run16.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031))).map Grid.toRows)
private def box5188_10_gram11_run24 : Option (Grid 12) := box5188_10_gram11_run24Rows.map Grid.ofRows
private theorem box5188_10_gram11_run24_eq : (box5188_10_gram11_run16.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031)) = box5188_10_gram11_run24 := by decide +kernel

private def box5188_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram11_run24.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b15261529142653291325132))).map Grid.toRows)
private def box5188_10_gram11_run32 : Option (Grid 12) := box5188_10_gram11_run32Rows.map Grid.ofRows
private theorem box5188_10_gram11_run32_eq : (box5188_10_gram11_run24.bind (run row5188Orientation.signs 8 0x91b661b5b165b194b45354925362b15261529142653291325132)) = box5188_10_gram11_run32 := by decide +kernel

private def box5188_10_gram11_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram11_run32.bind (run row5188Orientation.signs 5 0x91b661b5b165b194b453))).map Grid.toRows)
private def box5188_10_gram11_run40 : Option (Grid 12) := box5188_10_gram11_run40Rows.map Grid.ofRows
private theorem box5188_10_gram11_run40_eq : (box5188_10_gram11_run32.bind (run row5188Orientation.signs 5 0x91b661b5b165b194b453)) = box5188_10_gram11_run40 := by decide +kernel

private theorem box5188_10_gram11_run : box5188_10_gram7_right.bind (run row5188Orientation.signs 45 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031962175216521432142305120729371437192519250629132603272614031432140217230213042103210769342932130) = box5188_10_gram11_run40 :=
  run_from_eq row5188Orientation.signs 8 37 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031962175216521432142305120729371437192519250629132603272614031432140217230213042103210769342932130 box5188_10_gram11_run0_eq (run_from_eq row5188Orientation.signs 8 29 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b396536240319621752165214321423051207293714371925192506291326032726140314321 box5188_10_gram11_run8_eq (run_from_eq row5188Orientation.signs 8 21 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b3965362403196217521652143214230512072937143 box5188_10_gram11_run16_eq (run_from_eq row5188Orientation.signs 8 13 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031 box5188_10_gram11_run24_eq (run_from_eq row5188Orientation.signs 8 5 0x91b661b5b165b194b45354925362b15261529142653291325132 box5188_10_gram11_run32_eq (box5188_10_gram11_run40_eq)))))

def box5188_10_gram11 : Tree 12 := .close 45 0x91b661b5b165b194b45354925362b1526152914265329132513296214230213032105397b39653624031962175216521432142305120729371437192519250629132603272614031432140217230213042103210769342932130
private theorem box5188_10_gram11_checked : box5188_10_gram11.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram7_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram11_run (by decide +kernel)

def box5188_10_gram7 : Tree 12 := .split 0 0x0 2 3 (84284520455914) box5188_10_gram8 box5188_10_gram11
private theorem box5188_10_gram7_checked : box5188_10_gram7.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram7_run box5188_10_gram7_left_eq box5188_10_gram7_right_eq box5188_10_gram8_checked box5188_10_gram11_checked

def box5188_10_gram3 : Tree 12 := .split 1 0x7295 3 9 (-149658306253277) box5188_10_gram4 box5188_10_gram7
private theorem box5188_10_gram3_checked : box5188_10_gram3.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram2_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram3_run box5188_10_gram3_left_eq box5188_10_gram3_right_eq box5188_10_gram4_checked box5188_10_gram7_checked

private def box5188_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram2_right.bind (run row5188Orientation.signs 8 0x42104031432142104031729542959132))).map Grid.toRows)
private def box5188_10_gram12_run0 : Option (Grid 12) := box5188_10_gram12_run0Rows.map Grid.ofRows
private theorem box5188_10_gram12_run0_eq : (box5188_10_gram2_right.bind (run row5188Orientation.signs 8 0x42104031432142104031729542959132)) = box5188_10_gram12_run0 := by decide +kernel

private theorem box5188_10_gram12_run : box5188_10_gram2_right.bind (run row5188Orientation.signs 8 0x42104031432142104031729542959132) = box5188_10_gram12_run0 :=
  box5188_10_gram12_run0_eq

private def box5188_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram12_run0 0 0 2 3 (84284520455914) false).map Grid.toRows)
private def box5188_10_gram12_left : Option (Grid 12) := box5188_10_gram12_leftRows.map Grid.ofRows
private theorem box5188_10_gram12_left_eq : splitChild? row5188Orientation.signs box5188_10_gram12_run0 0 0 2 3 (84284520455914) false = box5188_10_gram12_left := by decide +kernel

private def box5188_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_10_gram12_run0 0 0 2 3 (84284520455914) true).map Grid.toRows)
private def box5188_10_gram12_right : Option (Grid 12) := box5188_10_gram12_rightRows.map Grid.ofRows
private theorem box5188_10_gram12_right_eq : splitChild? row5188Orientation.signs box5188_10_gram12_run0 0 0 2 3 (84284520455914) true = box5188_10_gram12_right := by decide +kernel

private def box5188_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram12_left.bind (run row5188Orientation.signs 8 0x42939273724393424321423021303297729572934293927372434031932143214270213032974293724391323261403193214321613042104293216391326032326140319321432172302130))).map Grid.toRows)
private def box5188_10_gram13_run0 : Option (Grid 12) := box5188_10_gram13_run0Rows.map Grid.ofRows
private theorem box5188_10_gram13_run0_eq : (box5188_10_gram12_left.bind (run row5188Orientation.signs 8 0x42939273724393424321423021303297729572934293927372434031932143214270213032974293724391323261403193214321613042104293216391326032326140319321432172302130)) = box5188_10_gram13_run0 := by decide +kernel

private def box5188_10_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram13_run0.bind (run row5188Orientation.signs 8 0x429392737243934243214230213032977295729342939273724340319321432142702130329742937243913232614031932143216130421042932163))).map Grid.toRows)
private def box5188_10_gram13_run8 : Option (Grid 12) := box5188_10_gram13_run8Rows.map Grid.ofRows
private theorem box5188_10_gram13_run8_eq : (box5188_10_gram13_run0.bind (run row5188Orientation.signs 8 0x429392737243934243214230213032977295729342939273724340319321432142702130329742937243913232614031932143216130421042932163)) = box5188_10_gram13_run8 := by decide +kernel

private def box5188_10_gram13_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram13_run8.bind (run row5188Orientation.signs 8 0x4293927372439342432142302130329772957293429392737243403193214321427021303297429372439132))).map Grid.toRows)
private def box5188_10_gram13_run16 : Option (Grid 12) := box5188_10_gram13_run16Rows.map Grid.ofRows
private theorem box5188_10_gram13_run16_eq : (box5188_10_gram13_run8.bind (run row5188Orientation.signs 8 0x4293927372439342432142302130329772957293429392737243403193214321427021303297429372439132)) = box5188_10_gram13_run16 := by decide +kernel

private def box5188_10_gram13_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram13_run16.bind (run row5188Orientation.signs 8 0x42939273724393424321423021303297729572934293927372434031))).map Grid.toRows)
private def box5188_10_gram13_run24 : Option (Grid 12) := box5188_10_gram13_run24Rows.map Grid.ofRows
private theorem box5188_10_gram13_run24_eq : (box5188_10_gram13_run16.bind (run row5188Orientation.signs 8 0x42939273724393424321423021303297729572934293927372434031)) = box5188_10_gram13_run24 := by decide +kernel

private def box5188_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram13_run24.bind (run row5188Orientation.signs 6 0x429392737243934243214230))).map Grid.toRows)
private def box5188_10_gram13_run32 : Option (Grid 12) := box5188_10_gram13_run32Rows.map Grid.ofRows
private theorem box5188_10_gram13_run32_eq : (box5188_10_gram13_run24.bind (run row5188Orientation.signs 6 0x429392737243934243214230)) = box5188_10_gram13_run32 := by decide +kernel

private theorem box5188_10_gram13_run : box5188_10_gram12_left.bind (run row5188Orientation.signs 38 0x42939273724393424321423021303297729572934293927372434031932143214270213032974293724391323261403193214321613042104293216391326032326140319321432172302130) = box5188_10_gram13_run32 :=
  run_from_eq row5188Orientation.signs 8 30 0x42939273724393424321423021303297729572934293927372434031932143214270213032974293724391323261403193214321613042104293216391326032326140319321432172302130 box5188_10_gram13_run0_eq (run_from_eq row5188Orientation.signs 8 22 0x429392737243934243214230213032977295729342939273724340319321432142702130329742937243913232614031932143216130421042932163 box5188_10_gram13_run8_eq (run_from_eq row5188Orientation.signs 8 14 0x4293927372439342432142302130329772957293429392737243403193214321427021303297429372439132 box5188_10_gram13_run16_eq (run_from_eq row5188Orientation.signs 8 6 0x42939273724393424321423021303297729572934293927372434031 box5188_10_gram13_run24_eq (box5188_10_gram13_run32_eq))))

def box5188_10_gram13 : Tree 12 := .close 38 0x42939273724393424321423021303297729572934293927372434031932143214270213032974293724391323261403193214321613042104293216391326032326140319321432172302130
private theorem box5188_10_gram13_checked : box5188_10_gram13.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box5188_10_gram13_run (by decide +kernel)

private def box5188_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram12_right.bind (run row5188Orientation.signs 8 0x432032977295729342939273726332414031762193214321213042103210769342939673714391329621762193212130))).map Grid.toRows)
private def box5188_10_gram14_run0 : Option (Grid 12) := box5188_10_gram14_run0Rows.map Grid.ofRows
private theorem box5188_10_gram14_run0_eq : (box5188_10_gram12_right.bind (run row5188Orientation.signs 8 0x432032977295729342939273726332414031762193214321213042103210769342939673714391329621762193212130)) = box5188_10_gram14_run0 := by decide +kernel

private def box5188_10_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram14_run0.bind (run row5188Orientation.signs 8 0x4320329772957293429392737263324140317621932143212130421032107693))).map Grid.toRows)
private def box5188_10_gram14_run8 : Option (Grid 12) := box5188_10_gram14_run8Rows.map Grid.ofRows
private theorem box5188_10_gram14_run8_eq : (box5188_10_gram14_run0.bind (run row5188Orientation.signs 8 0x4320329772957293429392737263324140317621932143212130421032107693)) = box5188_10_gram14_run8 := by decide +kernel

private def box5188_10_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_10_gram14_run8.bind (run row5188Orientation.signs 8 0x43203297729572934293927372633241))).map Grid.toRows)
private def box5188_10_gram14_run16 : Option (Grid 12) := box5188_10_gram14_run16Rows.map Grid.ofRows
private theorem box5188_10_gram14_run16_eq : (box5188_10_gram14_run8.bind (run row5188Orientation.signs 8 0x43203297729572934293927372633241)) = box5188_10_gram14_run16 := by decide +kernel

private theorem box5188_10_gram14_run : box5188_10_gram12_right.bind (run row5188Orientation.signs 24 0x432032977295729342939273726332414031762193214321213042103210769342939673714391329621762193212130) = box5188_10_gram14_run16 :=
  run_from_eq row5188Orientation.signs 8 16 0x432032977295729342939273726332414031762193214321213042103210769342939673714391329621762193212130 box5188_10_gram14_run0_eq (run_from_eq row5188Orientation.signs 8 8 0x4320329772957293429392737263324140317621932143212130421032107693 box5188_10_gram14_run8_eq (box5188_10_gram14_run16_eq))

def box5188_10_gram14 : Tree 12 := .close 24 0x432032977295729342939273726332414031762193214321213042103210769342939673714391329621762193212130
private theorem box5188_10_gram14_checked : box5188_10_gram14.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box5188_10_gram14_run (by decide +kernel)

def box5188_10_gram12 : Tree 12 := .split 8 0x42104031432142104031729542959132 2 3 (84284520455914) box5188_10_gram13 box5188_10_gram14
private theorem box5188_10_gram12_checked : box5188_10_gram12.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box5188_10_gram12_run box5188_10_gram12_left_eq box5188_10_gram12_right_eq box5188_10_gram13_checked box5188_10_gram14_checked

def box5188_10_gram2 : Tree 12 := .split 0 0x0 2 9 (69685450903131) box5188_10_gram3 box5188_10_gram12
theorem box5188_10_gram2_checked : box5188_10_gram2.checkToFrom row5188Orientation.signs (fun _ => false) box5188_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box5188_10_gram2_run box5188_10_gram2_left_eq box5188_10_gram2_right_eq box5188_10_gram3_checked box5188_10_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
