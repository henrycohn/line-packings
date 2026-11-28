module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram949_right.bind (run row12112Orientation.signs 9 0x75637263b1207683b0635162653261326032))).map Grid.toRows)
private def box12112_31_gram989_run0 : Option (Grid 12) := box12112_31_gram989_run0Rows.map Grid.ofRows
private theorem box12112_31_gram989_run0_eq : (box12112_31_gram949_right.bind (run row12112Orientation.signs 9 0x75637263b1207683b0635162653261326032)) = box12112_31_gram989_run0 := by decide +kernel

private theorem box12112_31_gram989_run : box12112_31_gram949_right.bind (run row12112Orientation.signs 9 0x75637263b1207683b0635162653261326032) = box12112_31_gram989_run0 :=
  box12112_31_gram989_run0_eq

private def box12112_31_gram989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram989_run0 0 0 2 8 (-142471575078896) false).map Grid.toRows)
private def box12112_31_gram989_left : Option (Grid 12) := box12112_31_gram989_leftRows.map Grid.ofRows
private theorem box12112_31_gram989_left_eq : splitChild? row12112Orientation.signs box12112_31_gram989_run0 0 0 2 8 (-142471575078896) false = box12112_31_gram989_left := by decide +kernel

private def box12112_31_gram989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram989_run0 0 0 2 8 (-142471575078896) true).map Grid.toRows)
private def box12112_31_gram989_right : Option (Grid 12) := box12112_31_gram989_rightRows.map Grid.ofRows
private theorem box12112_31_gram989_right_eq : splitChild? row12112Orientation.signs box12112_31_gram989_run0 0 0 2 8 (-142471575078896) true = box12112_31_gram989_right := by decide +kernel

private theorem box12112_31_gram990_run : box12112_31_gram989_left.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram989_left :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram989_left

private def box12112_31_gram990_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram989_left 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram990_left : Option (Grid 12) := box12112_31_gram990_leftRows.map Grid.ofRows
private theorem box12112_31_gram990_left_eq : splitChild? row12112Orientation.signs box12112_31_gram989_left 0 0 2 3 (65859129172348) false = box12112_31_gram990_left := by decide +kernel

private def box12112_31_gram990_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram989_left 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram990_right : Option (Grid 12) := box12112_31_gram990_rightRows.map Grid.ofRows
private theorem box12112_31_gram990_right_eq : splitChild? row12112Orientation.signs box12112_31_gram989_left 0 0 2 3 (65859129172348) true = box12112_31_gram990_right := by decide +kernel

private def box12112_31_gram991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram990_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b36272858673b263b372b36276327521b263b372b362513272857183b2635382b3728132927182317521728371838152813251322130))).map Grid.toRows)
private def box12112_31_gram991_run0 : Option (Grid 12) := box12112_31_gram991_run0Rows.map Grid.ofRows
private theorem box12112_31_gram991_run0_eq : (box12112_31_gram990_left.bind (run row12112Orientation.signs 32 0xb263b372b362b263b372b362b263b372b36272858673b263b372b36276327521b263b372b362513272857183b2635382b3728132927182317521728371838152813251322130)) = box12112_31_gram991_run0 := by decide +kernel

private def box12112_31_gram991_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram991_run0.bind (run row12112Orientation.signs 3 0xb263b372b362))).map Grid.toRows)
private def box12112_31_gram991_run32 : Option (Grid 12) := box12112_31_gram991_run32Rows.map Grid.ofRows
private theorem box12112_31_gram991_run32_eq : (box12112_31_gram991_run0.bind (run row12112Orientation.signs 3 0xb263b372b362)) = box12112_31_gram991_run32 := by decide +kernel

private theorem box12112_31_gram991_run : box12112_31_gram990_left.bind (run row12112Orientation.signs 35 0xb263b372b362b263b372b362b263b372b36272858673b263b372b36276327521b263b372b362513272857183b2635382b3728132927182317521728371838152813251322130) = box12112_31_gram991_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb263b372b362b263b372b362b263b372b36272858673b263b372b36276327521b263b372b362513272857183b2635382b3728132927182317521728371838152813251322130 box12112_31_gram991_run0_eq (box12112_31_gram991_run32_eq)

private def box12112_31_gram991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram991_run32 0 0 3 6 (104251351509759) false).map Grid.toRows)
private def box12112_31_gram991_left : Option (Grid 12) := box12112_31_gram991_leftRows.map Grid.ofRows
private theorem box12112_31_gram991_left_eq : splitChild? row12112Orientation.signs box12112_31_gram991_run32 0 0 3 6 (104251351509759) false = box12112_31_gram991_left := by decide +kernel

private def box12112_31_gram991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram991_run32 0 0 3 6 (104251351509759) true).map Grid.toRows)
private def box12112_31_gram991_right : Option (Grid 12) := box12112_31_gram991_rightRows.map Grid.ofRows
private theorem box12112_31_gram991_right_eq : splitChild? row12112Orientation.signs box12112_31_gram991_run32 0 0 3 6 (104251351509759) true = box12112_31_gram991_right := by decide +kernel

private def box12112_31_gram992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram991_left.bind (run row12112Orientation.signs 32 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362a152b1324391648184baa2b893b6a8b57285b8738673b5637563b26376b2b372b362b980a194b873b263b063b372b362916290628062763265326132b0326032))).map Grid.toRows)
private def box12112_31_gram992_run0 : Option (Grid 12) := box12112_31_gram992_run0Rows.map Grid.ofRows
private theorem box12112_31_gram992_run0_eq : (box12112_31_gram991_left.bind (run row12112Orientation.signs 32 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362a152b1324391648184baa2b893b6a8b57285b8738673b5637563b26376b2b372b362b980a194b873b263b063b372b362916290628062763265326132b0326032)) = box12112_31_gram992_run0 := by decide +kernel

private def box12112_31_gram992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram992_run0.bind (run row12112Orientation.signs 25 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362))).map Grid.toRows)
private def box12112_31_gram992_run32 : Option (Grid 12) := box12112_31_gram992_run32Rows.map Grid.ofRows
private theorem box12112_31_gram992_run32_eq : (box12112_31_gram992_run0.bind (run row12112Orientation.signs 25 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362)) = box12112_31_gram992_run32 := by decide +kernel

private theorem box12112_31_gram992_run : box12112_31_gram991_left.bind (run row12112Orientation.signs 57 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362a152b1324391648184baa2b893b6a8b57285b8738673b5637563b26376b2b372b362b980a194b873b263b063b372b362916290628062763265326132b0326032) = box12112_31_gram992_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362a152b1324391648184baa2b893b6a8b57285b8738673b5637563b26376b2b372b362b980a194b873b263b063b372b362916290628062763265326132b0326032 box12112_31_gram992_run0_eq (box12112_31_gram992_run32_eq)

def box12112_31_gram992 : Tree 12 := .close 57 0x321021b77285b1a4b263b372b362a152b43242517521432151baa2b8549642969286a8b542a59583b873b563b263b372b362a152b1324391648184baa2b893b6a8b57285b8738673b5637563b26376b2b372b362b980a194b873b263b063b372b362916290628062763265326132b0326032
private theorem box12112_31_gram992_checked : box12112_31_gram992.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram991_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram992_run (by decide +kernel)

private def box12112_31_gram993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram991_right.bind (run row12112Orientation.signs 5 0x803232b6b372b263b362))).map Grid.toRows)
private def box12112_31_gram993_run0 : Option (Grid 12) := box12112_31_gram993_run0Rows.map Grid.ofRows
private theorem box12112_31_gram993_run0_eq : (box12112_31_gram991_right.bind (run row12112Orientation.signs 5 0x803232b6b372b263b362)) = box12112_31_gram993_run0 := by decide +kernel

private theorem box12112_31_gram993_run : box12112_31_gram991_right.bind (run row12112Orientation.signs 5 0x803232b6b372b263b362) = box12112_31_gram993_run0 :=
  box12112_31_gram993_run0_eq

def box12112_31_gram993 : Tree 12 := .close 5 0x803232b6b372b263b362
private theorem box12112_31_gram993_checked : box12112_31_gram993.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram991_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram993_run (by decide +kernel)

def box12112_31_gram991 : Tree 12 := .split 35 0xb263b372b362b263b372b362b263b372b36272858673b263b372b36276327521b263b372b362513272857183b2635382b3728132927182317521728371838152813251322130 3 6 (104251351509759) box12112_31_gram992 box12112_31_gram993
private theorem box12112_31_gram991_checked : box12112_31_gram991.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram990_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram991_run box12112_31_gram991_left_eq box12112_31_gram991_right_eq box12112_31_gram992_checked box12112_31_gram993_checked

private def box12112_31_gram994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram990_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_31_gram994_run0 : Option (Grid 12) := box12112_31_gram994_run0Rows.map Grid.ofRows
private theorem box12112_31_gram994_run0_eq : (box12112_31_gram990_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_31_gram994_run0 := by decide +kernel

private theorem box12112_31_gram994_run : box12112_31_gram990_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_31_gram994_run0 :=
  box12112_31_gram994_run0_eq

def box12112_31_gram994 : Tree 12 := .close 1 0x8032
private theorem box12112_31_gram994_checked : box12112_31_gram994.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram990_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram994_run (by decide +kernel)

def box12112_31_gram990 : Tree 12 := .split 0 0x0 2 3 (65859129172348) box12112_31_gram991 box12112_31_gram994
private theorem box12112_31_gram990_checked : box12112_31_gram990.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram989_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram990_run box12112_31_gram990_left_eq box12112_31_gram990_right_eq box12112_31_gram991_checked box12112_31_gram994_checked

private def box12112_31_gram995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram989_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b362b263b372b362b263b3727285b263))).map Grid.toRows)
private def box12112_31_gram995_run0 : Option (Grid 12) := box12112_31_gram995_run0Rows.map Grid.ofRows
private theorem box12112_31_gram995_run0_eq : (box12112_31_gram989_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b362b263b372b362b263b3727285b263)) = box12112_31_gram995_run0 := by decide +kernel

private theorem box12112_31_gram995_run : box12112_31_gram989_right.bind (run row12112Orientation.signs 14 0xb263b372b263b372b263b372b362b263b372b362b263b3727285b263) = box12112_31_gram995_run0 :=
  box12112_31_gram995_run0_eq

private def box12112_31_gram995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram995_run0 0 0 2 3 (65859129172348) false).map Grid.toRows)
private def box12112_31_gram995_left : Option (Grid 12) := box12112_31_gram995_leftRows.map Grid.ofRows
private theorem box12112_31_gram995_left_eq : splitChild? row12112Orientation.signs box12112_31_gram995_run0 0 0 2 3 (65859129172348) false = box12112_31_gram995_left := by decide +kernel

private def box12112_31_gram995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram995_run0 0 0 2 3 (65859129172348) true).map Grid.toRows)
private def box12112_31_gram995_right : Option (Grid 12) := box12112_31_gram995_rightRows.map Grid.ofRows
private theorem box12112_31_gram995_right_eq : splitChild? row12112Orientation.signs box12112_31_gram995_run0 0 0 2 3 (65859129172348) true = box12112_31_gram995_right := by decide +kernel

private def box12112_31_gram996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram995_left.bind (run row12112Orientation.signs 32 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062b5327132b032728572b3b263b372b3629271b98075b872b3b873b563b263b063b372b3629062713272857563b2637263b372b3629162b0626532603292712130))).map Grid.toRows)
private def box12112_31_gram996_run0 : Option (Grid 12) := box12112_31_gram996_run0Rows.map Grid.ofRows
private theorem box12112_31_gram996_run0_eq : (box12112_31_gram995_left.bind (run row12112Orientation.signs 32 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062b5327132b032728572b3b263b372b3629271b98075b872b3b873b563b263b063b372b3629062713272857563b2637263b372b3629162b0626532603292712130)) = box12112_31_gram996_run0 := by decide +kernel

private def box12112_31_gram996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram996_run0.bind (run row12112Orientation.signs 32 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062))).map Grid.toRows)
private def box12112_31_gram996_run32 : Option (Grid 12) := box12112_31_gram996_run32Rows.map Grid.ofRows
private theorem box12112_31_gram996_run32_eq : (box12112_31_gram996_run0.bind (run row12112Orientation.signs 32 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062)) = box12112_31_gram996_run32 := by decide +kernel

private def box12112_31_gram996_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram996_run32.bind (run row12112Orientation.signs 30 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152))).map Grid.toRows)
private def box12112_31_gram996_run64 : Option (Grid 12) := box12112_31_gram996_run64Rows.map Grid.ofRows
private theorem box12112_31_gram996_run64_eq : (box12112_31_gram996_run32.bind (run row12112Orientation.signs 30 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152)) = box12112_31_gram996_run64 := by decide +kernel

private theorem box12112_31_gram996_run : box12112_31_gram995_left.bind (run row12112Orientation.signs 94 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062b5327132b032728572b3b263b372b3629271b98075b872b3b873b563b263b063b372b3629062713272857563b2637263b372b3629162b0626532603292712130) = box12112_31_gram996_run64 :=
  run_from_eq row12112Orientation.signs 32 62 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062b5327132b032728572b3b263b372b3629271b98075b872b3b873b563b263b063b372b3629062713272857563b2637263b372b3629162b0626532603292712130 box12112_31_gram996_run0_eq (run_from_eq row12112Orientation.signs 32 30 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062 box12112_31_gram996_run32_eq (box12112_31_gram996_run64_eq))

def box12112_31_gram996 : Tree 12 := .close 94 0xb32121b7b1a4a194b263b3729172b362a152b432713242514321421051baa2b85496a8b542a5a19472b3b5839583b873b263b37293729172b362a152b5326532b132713251324391403153b8a2b893b6a8b572b3b583b873b263b3729172b362b5324391b98053b893b672b380b3b873b263b37293729172b3629062b5327132b032728572b3b263b372b3629271b98075b872b3b873b563b263b063b372b3629062713272857563b2637263b372b3629162b0626532603292712130
private theorem box12112_31_gram996_checked : box12112_31_gram996.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram995_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram996_run (by decide +kernel)

private def box12112_31_gram997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram995_right.bind (run row12112Orientation.signs 13 0x92717285b263b372b36275217283b263b372b362b06251322130))).map Grid.toRows)
private def box12112_31_gram997_run0 : Option (Grid 12) := box12112_31_gram997_run0Rows.map Grid.ofRows
private theorem box12112_31_gram997_run0_eq : (box12112_31_gram995_right.bind (run row12112Orientation.signs 13 0x92717285b263b372b36275217283b263b372b362b06251322130)) = box12112_31_gram997_run0 := by decide +kernel

private theorem box12112_31_gram997_run : box12112_31_gram995_right.bind (run row12112Orientation.signs 13 0x92717285b263b372b36275217283b263b372b362b06251322130) = box12112_31_gram997_run0 :=
  box12112_31_gram997_run0_eq

private def box12112_31_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram997_run0 0 0 3 6 (104251351509759) false).map Grid.toRows)
private def box12112_31_gram997_left : Option (Grid 12) := box12112_31_gram997_leftRows.map Grid.ofRows
private theorem box12112_31_gram997_left_eq : splitChild? row12112Orientation.signs box12112_31_gram997_run0 0 0 3 6 (104251351509759) false = box12112_31_gram997_left := by decide +kernel

private def box12112_31_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram997_run0 0 0 3 6 (104251351509759) true).map Grid.toRows)
private def box12112_31_gram997_right : Option (Grid 12) := box12112_31_gram997_rightRows.map Grid.ofRows
private theorem box12112_31_gram997_right_eq : splitChild? row12112Orientation.signs box12112_31_gram997_run0 0 0 3 6 (104251351509759) true = box12112_31_gram997_right := by decide +kernel

private def box12112_31_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram997_left.bind (run row12112Orientation.signs 29 0xb263b372b3624210b263b372b362403143918673b26372637063b372b362936276329271a1947683b2637263b372b36291629062653261326032))).map Grid.toRows)
private def box12112_31_gram998_run0 : Option (Grid 12) := box12112_31_gram998_run0Rows.map Grid.ofRows
private theorem box12112_31_gram998_run0_eq : (box12112_31_gram997_left.bind (run row12112Orientation.signs 29 0xb263b372b3624210b263b372b362403143918673b26372637063b372b362936276329271a1947683b2637263b372b36291629062653261326032)) = box12112_31_gram998_run0 := by decide +kernel

private theorem box12112_31_gram998_run : box12112_31_gram997_left.bind (run row12112Orientation.signs 29 0xb263b372b3624210b263b372b362403143918673b26372637063b372b362936276329271a1947683b2637263b372b36291629062653261326032) = box12112_31_gram998_run0 :=
  box12112_31_gram998_run0_eq

private def box12112_31_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram998_run0 0 0 2 8 (-131267027983806) false).map Grid.toRows)
private def box12112_31_gram998_left : Option (Grid 12) := box12112_31_gram998_leftRows.map Grid.ofRows
private theorem box12112_31_gram998_left_eq : splitChild? row12112Orientation.signs box12112_31_gram998_run0 0 0 2 8 (-131267027983806) false = box12112_31_gram998_left := by decide +kernel

private def box12112_31_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram998_run0 0 0 2 8 (-131267027983806) true).map Grid.toRows)
private def box12112_31_gram998_right : Option (Grid 12) := box12112_31_gram998_rightRows.map Grid.ofRows
private theorem box12112_31_gram998_right_eq : splitChild? row12112Orientation.signs box12112_31_gram998_run0 0 0 2 8 (-131267027983806) true = box12112_31_gram998_right := by decide +kernel

private def box12112_31_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram998_left.bind (run row12112Orientation.signs 32 0xb142b13242b1b241b421b3214296b194b263b372b362b432b13242b1645143514251b98054bab873b263b063b582b372b172b3626532b432b1327132513290714321728572837183b873b26342535382b372b36280628132))).map Grid.toRows)
private def box12112_31_gram999_run0 : Option (Grid 12) := box12112_31_gram999_run0Rows.map Grid.ofRows
private theorem box12112_31_gram999_run0_eq : (box12112_31_gram998_left.bind (run row12112Orientation.signs 32 0xb142b13242b1b241b421b3214296b194b263b372b362b432b13242b1645143514251b98054bab873b263b063b582b372b172b3626532b432b1327132513290714321728572837183b873b26342535382b372b36280628132)) = box12112_31_gram999_run0 := by decide +kernel

private def box12112_31_gram999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram999_run0.bind (run row12112Orientation.signs 12 0xb142b13242b1b241b421b3214296b194b263b372b362b432))).map Grid.toRows)
private def box12112_31_gram999_run32 : Option (Grid 12) := box12112_31_gram999_run32Rows.map Grid.ofRows
private theorem box12112_31_gram999_run32_eq : (box12112_31_gram999_run0.bind (run row12112Orientation.signs 12 0xb142b13242b1b241b421b3214296b194b263b372b362b432)) = box12112_31_gram999_run32 := by decide +kernel

private theorem box12112_31_gram999_run : box12112_31_gram998_left.bind (run row12112Orientation.signs 44 0xb142b13242b1b241b421b3214296b194b263b372b362b432b13242b1645143514251b98054bab873b263b063b582b372b172b3626532b432b1327132513290714321728572837183b873b26342535382b372b36280628132) = box12112_31_gram999_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb142b13242b1b241b421b3214296b194b263b372b362b432b13242b1645143514251b98054bab873b263b063b582b372b172b3626532b432b1327132513290714321728572837183b873b26342535382b372b36280628132 box12112_31_gram999_run0_eq (box12112_31_gram999_run32_eq)

def box12112_31_gram999 : Tree 12 := .close 44 0xb142b13242b1b241b421b3214296b194b263b372b362b432b13242b1645143514251b98054bab873b263b063b582b372b172b3626532b432b1327132513290714321728572837183b873b26342535382b372b36280628132
private theorem box12112_31_gram999_checked : box12112_31_gram999.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram998_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram999_run (by decide +kernel)

private def box12112_31_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram998_right.bind (run row12112Orientation.signs 32 0x8173814343b271b2b3728452b142b43242b1b4514351425154ba51bab1a4b582a152b432b1324321a2b8a8b542a5b873b263b582b372b3624391a2b893b6a8b5b873b563b263b982b582b372b362936292717285b873))).map Grid.toRows)
private def box12112_31_gram1000_run0 : Option (Grid 12) := box12112_31_gram1000_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1000_run0_eq : (box12112_31_gram998_right.bind (run row12112Orientation.signs 32 0x8173814343b271b2b3728452b142b43242b1b4514351425154ba51bab1a4b582a152b432b1324321a2b8a8b542a5b873b263b582b372b3624391a2b893b6a8b5b873b563b263b982b582b372b362936292717285b873)) = box12112_31_gram1000_run0 := by decide +kernel

private def box12112_31_gram1000_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1000_run0.bind (run row12112Orientation.signs 11 0x8173814343b271b2b3728452b142b43242b1b4514351))).map Grid.toRows)
private def box12112_31_gram1000_run32 : Option (Grid 12) := box12112_31_gram1000_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1000_run32_eq : (box12112_31_gram1000_run0.bind (run row12112Orientation.signs 11 0x8173814343b271b2b3728452b142b43242b1b4514351)) = box12112_31_gram1000_run32 := by decide +kernel

private theorem box12112_31_gram1000_run : box12112_31_gram998_right.bind (run row12112Orientation.signs 43 0x8173814343b271b2b3728452b142b43242b1b4514351425154ba51bab1a4b582a152b432b1324321a2b8a8b542a5b873b263b582b372b3624391a2b893b6a8b5b873b563b263b982b582b372b362936292717285b873) = box12112_31_gram1000_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x8173814343b271b2b3728452b142b43242b1b4514351425154ba51bab1a4b582a152b432b1324321a2b8a8b542a5b873b263b582b372b3624391a2b893b6a8b5b873b563b263b982b582b372b362936292717285b873 box12112_31_gram1000_run0_eq (box12112_31_gram1000_run32_eq)

def box12112_31_gram1000 : Tree 12 := .close 43 0x8173814343b271b2b3728452b142b43242b1b4514351425154ba51bab1a4b582a152b432b1324321a2b8a8b542a5b873b263b582b372b3624391a2b893b6a8b5b873b563b263b982b582b372b362936292717285b873
private theorem box12112_31_gram1000_checked : box12112_31_gram1000.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram998_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1000_run (by decide +kernel)

def box12112_31_gram998 : Tree 12 := .split 29 0xb263b372b3624210b263b372b362403143918673b26372637063b372b362936276329271a1947683b2637263b372b36291629062653261326032 2 8 (-131267027983806) box12112_31_gram999 box12112_31_gram1000
private theorem box12112_31_gram998_checked : box12112_31_gram998.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram997_left = true :=
  Tree.checkToFrom_split_eq box12112_31_gram998_run box12112_31_gram998_left_eq box12112_31_gram998_right_eq box12112_31_gram999_checked box12112_31_gram1000_checked

private def box12112_31_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram997_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263b372b362a1526532b13251324391403153b8a2b893b6a8b5b583b873b563b263b372b362653243915386a19472b38673b263b372b36293629162763265326132))).map Grid.toRows)
private def box12112_31_gram1001_run0 : Option (Grid 12) := box12112_31_gram1001_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1001_run0_eq : (box12112_31_gram997_right.bind (run row12112Orientation.signs 32 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263b372b362a1526532b13251324391403153b8a2b893b6a8b5b583b873b563b263b372b362653243915386a19472b38673b263b372b36293629162763265326132)) = box12112_31_gram1001_run0 := by decide +kernel

private def box12112_31_gram1001_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1001_run0.bind (run row12112Orientation.signs 14 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263))).map Grid.toRows)
private def box12112_31_gram1001_run32 : Option (Grid 12) := box12112_31_gram1001_run32Rows.map Grid.ofRows
private theorem box12112_31_gram1001_run32_eq : (box12112_31_gram1001_run0.bind (run row12112Orientation.signs 14 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263)) = box12112_31_gram1001_run32 := by decide +kernel

private theorem box12112_31_gram1001_run : box12112_31_gram997_right.bind (run row12112Orientation.signs 46 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263b372b362a1526532b13251324391403153b8a2b893b6a8b5b583b873b563b263b372b362653243915386a19472b38673b263b372b36293629162763265326132) = box12112_31_gram1001_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263b372b362a1526532b13251324391403153b8a2b893b6a8b5b583b873b563b263b372b362653243915386a19472b38673b263b372b36293629162763265326132 box12112_31_gram1001_run0_eq (box12112_31_gram1001_run32_eq)

def box12112_31_gram1001 : Tree 12 := .close 46 0xb1a4a152b432b1324321421051baa2b8a8b542a5b583b873b563b263b372b362a1526532b13251324391403153b8a2b893b6a8b5b583b873b563b263b372b362653243915386a19472b38673b263b372b36293629162763265326132
private theorem box12112_31_gram1001_checked : box12112_31_gram1001.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram997_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1001_run (by decide +kernel)

def box12112_31_gram997 : Tree 12 := .split 13 0x92717285b263b372b36275217283b263b372b362b06251322130 3 6 (104251351509759) box12112_31_gram998 box12112_31_gram1001
private theorem box12112_31_gram997_checked : box12112_31_gram997.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram995_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram997_run box12112_31_gram997_left_eq box12112_31_gram997_right_eq box12112_31_gram998_checked box12112_31_gram1001_checked

def box12112_31_gram995 : Tree 12 := .split 14 0xb263b372b263b372b263b372b362b263b372b362b263b3727285b263 2 3 (65859129172348) box12112_31_gram996 box12112_31_gram997
private theorem box12112_31_gram995_checked : box12112_31_gram995.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram989_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram995_run box12112_31_gram995_left_eq box12112_31_gram995_right_eq box12112_31_gram996_checked box12112_31_gram997_checked

def box12112_31_gram989 : Tree 12 := .split 9 0x75637263b1207683b0635162653261326032 2 8 (-142471575078896) box12112_31_gram990 box12112_31_gram995
theorem box12112_31_gram989_checked : box12112_31_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram949_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram989_run box12112_31_gram989_left_eq box12112_31_gram989_right_eq box12112_31_gram990_checked box12112_31_gram995_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
