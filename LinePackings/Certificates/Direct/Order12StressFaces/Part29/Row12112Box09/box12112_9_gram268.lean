module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box09.Bounds

/-! # Gram checks for row 12112 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_9_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram218_right.bind (run row12112Orientation.signs 1 0x6130))).map Grid.toRows)
private def box12112_9_gram268_run0 : Option (Grid 12) := box12112_9_gram268_run0Rows.map Grid.ofRows
private theorem box12112_9_gram268_run0_eq : (box12112_9_gram218_right.bind (run row12112Orientation.signs 1 0x6130)) = box12112_9_gram268_run0 := by decide +kernel

private theorem box12112_9_gram268_run : box12112_9_gram218_right.bind (run row12112Orientation.signs 1 0x6130) = box12112_9_gram268_run0 :=
  box12112_9_gram268_run0_eq

private def box12112_9_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram268_run0 0 0 2 8 (-65241769148658) false).map Grid.toRows)
private def box12112_9_gram268_left : Option (Grid 12) := box12112_9_gram268_leftRows.map Grid.ofRows
private theorem box12112_9_gram268_left_eq : splitChild? row12112Orientation.signs box12112_9_gram268_run0 0 0 2 8 (-65241769148658) false = box12112_9_gram268_left := by decide +kernel

private def box12112_9_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram268_run0 0 0 2 8 (-65241769148658) true).map Grid.toRows)
private def box12112_9_gram268_right : Option (Grid 12) := box12112_9_gram268_rightRows.map Grid.ofRows
private theorem box12112_9_gram268_right_eq : splitChild? row12112Orientation.signs box12112_9_gram268_run0 0 0 2 8 (-65241769148658) true = box12112_9_gram268_right := by decide +kernel

private theorem box12112_9_gram269_run : box12112_9_gram268_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram268_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram268_left

private def box12112_9_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram268_left 0 0 2 3 (51356565551508) false).map Grid.toRows)
private def box12112_9_gram269_left : Option (Grid 12) := box12112_9_gram269_leftRows.map Grid.ofRows
private theorem box12112_9_gram269_left_eq : splitChild? row12112Orientation.signs box12112_9_gram268_left 0 0 2 3 (51356565551508) false = box12112_9_gram269_left := by decide +kernel

private def box12112_9_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram268_left 0 0 2 3 (51356565551508) true).map Grid.toRows)
private def box12112_9_gram269_right : Option (Grid 12) := box12112_9_gram269_rightRows.map Grid.ofRows
private theorem box12112_9_gram269_right_eq : splitChild? row12112Orientation.signs box12112_9_gram268_left 0 0 2 3 (51356565551508) true = box12112_9_gram269_right := by decide +kernel

private def box12112_9_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram269_left.bind (run row12112Orientation.signs 5 0x72637683608286526532))).map Grid.toRows)
private def box12112_9_gram270_run0 : Option (Grid 12) := box12112_9_gram270_run0Rows.map Grid.ofRows
private theorem box12112_9_gram270_run0_eq : (box12112_9_gram269_left.bind (run row12112Orientation.signs 5 0x72637683608286526532)) = box12112_9_gram270_run0 := by decide +kernel

private theorem box12112_9_gram270_run : box12112_9_gram269_left.bind (run row12112Orientation.signs 5 0x72637683608286526532) = box12112_9_gram270_run0 :=
  box12112_9_gram270_run0_eq

private def box12112_9_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram270_run0 0 0 3 6 (-11003575320874) false).map Grid.toRows)
private def box12112_9_gram270_left : Option (Grid 12) := box12112_9_gram270_leftRows.map Grid.ofRows
private theorem box12112_9_gram270_left_eq : splitChild? row12112Orientation.signs box12112_9_gram270_run0 0 0 3 6 (-11003575320874) false = box12112_9_gram270_left := by decide +kernel

private def box12112_9_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram270_run0 0 0 3 6 (-11003575320874) true).map Grid.toRows)
private def box12112_9_gram270_right : Option (Grid 12) := box12112_9_gram270_rightRows.map Grid.ofRows
private theorem box12112_9_gram270_right_eq : splitChild? row12112Orientation.signs box12112_9_gram270_run0 0 0 3 6 (-11003575320874) true = box12112_9_gram270_right := by decide +kernel

private def box12112_9_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram270_left.bind (run row12112Orientation.signs 3 0x7683b2638632))).map Grid.toRows)
private def box12112_9_gram271_run0 : Option (Grid 12) := box12112_9_gram271_run0Rows.map Grid.ofRows
private theorem box12112_9_gram271_run0_eq : (box12112_9_gram270_left.bind (run row12112Orientation.signs 3 0x7683b2638632)) = box12112_9_gram271_run0 := by decide +kernel

private theorem box12112_9_gram271_run : box12112_9_gram270_left.bind (run row12112Orientation.signs 3 0x7683b2638632) = box12112_9_gram271_run0 :=
  box12112_9_gram271_run0_eq

private def box12112_9_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram271_run0 0 0 2 8 (-90694834756747) false).map Grid.toRows)
private def box12112_9_gram271_left : Option (Grid 12) := box12112_9_gram271_leftRows.map Grid.ofRows
private theorem box12112_9_gram271_left_eq : splitChild? row12112Orientation.signs box12112_9_gram271_run0 0 0 2 8 (-90694834756747) false = box12112_9_gram271_left := by decide +kernel

private def box12112_9_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram271_run0 0 0 2 8 (-90694834756747) true).map Grid.toRows)
private def box12112_9_gram271_right : Option (Grid 12) := box12112_9_gram271_rightRows.map Grid.ofRows
private theorem box12112_9_gram271_right_eq : splitChild? row12112Orientation.signs box12112_9_gram271_run0 0 0 2 8 (-90694834756747) true = box12112_9_gram271_right := by decide +kernel

private def box12112_9_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram271_left.bind (run row12112Orientation.signs 21 0xb283b873b26332b8b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b2767283))).map Grid.toRows)
private def box12112_9_gram272_run0 : Option (Grid 12) := box12112_9_gram272_run0Rows.map Grid.ofRows
private theorem box12112_9_gram272_run0_eq : (box12112_9_gram271_left.bind (run row12112Orientation.signs 21 0xb283b873b26332b8b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b2767283)) = box12112_9_gram272_run0 := by decide +kernel

private theorem box12112_9_gram272_run : box12112_9_gram271_left.bind (run row12112Orientation.signs 21 0xb283b873b26332b8b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b2767283) = box12112_9_gram272_run0 :=
  box12112_9_gram272_run0_eq

def box12112_9_gram272 : Tree 12 := .close 21 0xb283b873b26332b8b387b873b263b832b387b873b863b263b387b873b863b387b873b863b372b2767283
private theorem box12112_9_gram272_checked : box12112_9_gram272.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram271_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram272_run (by decide +kernel)

private def box12112_9_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram271_right.bind (run row12112Orientation.signs 4 0x63b7768363828632))).map Grid.toRows)
private def box12112_9_gram273_run0 : Option (Grid 12) := box12112_9_gram273_run0Rows.map Grid.ofRows
private theorem box12112_9_gram273_run0_eq : (box12112_9_gram271_right.bind (run row12112Orientation.signs 4 0x63b7768363828632)) = box12112_9_gram273_run0 := by decide +kernel

private theorem box12112_9_gram273_run : box12112_9_gram271_right.bind (run row12112Orientation.signs 4 0x63b7768363828632) = box12112_9_gram273_run0 :=
  box12112_9_gram273_run0_eq

def box12112_9_gram273 : Tree 12 := .close 4 0x63b7768363828632
private theorem box12112_9_gram273_checked : box12112_9_gram273.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram271_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram273_run (by decide +kernel)

def box12112_9_gram271 : Tree 12 := .split 3 0x7683b2638632 2 8 (-90694834756747) box12112_9_gram272 box12112_9_gram273
private theorem box12112_9_gram271_checked : box12112_9_gram271.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram270_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram271_run box12112_9_gram271_left_eq box12112_9_gram271_right_eq box12112_9_gram272_checked box12112_9_gram273_checked

private def box12112_9_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram270_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b863b563a6536532b1328132613251322130a3b763b7b387538632867683b873b173b863b263b372863263b732865186b276768372838263816351628632653261326130))).map Grid.toRows)
private def box12112_9_gram274_run0 : Option (Grid 12) := box12112_9_gram274_run0Rows.map Grid.ofRows
private theorem box12112_9_gram274_run0_eq : (box12112_9_gram270_right.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5b873b863b563a6536532b1328132613251322130a3b763b7b387538632867683b873b173b863b263b372863263b732865186b276768372838263816351628632653261326130)) = box12112_9_gram274_run0 := by decide +kernel

private def box12112_9_gram274_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram274_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a186a8b5b1a5b873b863b563))).map Grid.toRows)
private def box12112_9_gram274_run32 : Option (Grid 12) := box12112_9_gram274_run32Rows.map Grid.ofRows
private theorem box12112_9_gram274_run32_eq : (box12112_9_gram274_run0.bind (run row12112Orientation.signs 8 0x51baa1b8a186a8b5b1a5b873b863b563)) = box12112_9_gram274_run32 := by decide +kernel

private theorem box12112_9_gram274_run : box12112_9_gram270_right.bind (run row12112Orientation.signs 40 0x51baa1b8a186a8b5b1a5b873b863b563a6536532b1328132613251322130a3b763b7b387538632867683b873b173b863b263b372863263b732865186b276768372838263816351628632653261326130) = box12112_9_gram274_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0x51baa1b8a186a8b5b1a5b873b863b563a6536532b1328132613251322130a3b763b7b387538632867683b873b173b863b263b372863263b732865186b276768372838263816351628632653261326130 box12112_9_gram274_run0_eq (box12112_9_gram274_run32_eq)

def box12112_9_gram274 : Tree 12 := .close 40 0x51baa1b8a186a8b5b1a5b873b863b563a6536532b1328132613251322130a3b763b7b387538632867683b873b173b863b263b372863263b732865186b276768372838263816351628632653261326130
private theorem box12112_9_gram274_checked : box12112_9_gram274.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram270_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram274_run (by decide +kernel)

def box12112_9_gram270 : Tree 12 := .split 5 0x72637683608286526532 3 6 (-11003575320874) box12112_9_gram271 box12112_9_gram274
private theorem box12112_9_gram270_checked : box12112_9_gram270.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram269_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram270_run box12112_9_gram270_left_eq box12112_9_gram270_right_eq box12112_9_gram271_checked box12112_9_gram274_checked

private def box12112_9_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram269_right.bind (run row12112Orientation.signs 5 0x51205063653260322130))).map Grid.toRows)
private def box12112_9_gram275_run0 : Option (Grid 12) := box12112_9_gram275_run0Rows.map Grid.ofRows
private theorem box12112_9_gram275_run0_eq : (box12112_9_gram269_right.bind (run row12112Orientation.signs 5 0x51205063653260322130)) = box12112_9_gram275_run0 := by decide +kernel

private theorem box12112_9_gram275_run : box12112_9_gram269_right.bind (run row12112Orientation.signs 5 0x51205063653260322130) = box12112_9_gram275_run0 :=
  box12112_9_gram275_run0_eq

private def box12112_9_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram275_run0 0 0 3 6 (-11003575320874) false).map Grid.toRows)
private def box12112_9_gram275_left : Option (Grid 12) := box12112_9_gram275_leftRows.map Grid.ofRows
private theorem box12112_9_gram275_left_eq : splitChild? row12112Orientation.signs box12112_9_gram275_run0 0 0 3 6 (-11003575320874) false = box12112_9_gram275_left := by decide +kernel

private def box12112_9_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram275_run0 0 0 3 6 (-11003575320874) true).map Grid.toRows)
private def box12112_9_gram275_right : Option (Grid 12) := box12112_9_gram275_rightRows.map Grid.ofRows
private theorem box12112_9_gram275_right_eq : splitChild? row12112Orientation.signs box12112_9_gram275_run0 0 0 3 6 (-11003575320874) true = box12112_9_gram275_right := by decide +kernel

private def box12112_9_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram275_left.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_9_gram276_run0 : Option (Grid 12) := box12112_9_gram276_run0Rows.map Grid.ofRows
private theorem box12112_9_gram276_run0_eq : (box12112_9_gram275_left.bind (run row12112Orientation.signs 1 0x7263)) = box12112_9_gram276_run0 := by decide +kernel

private theorem box12112_9_gram276_run : box12112_9_gram275_left.bind (run row12112Orientation.signs 1 0x7263) = box12112_9_gram276_run0 :=
  box12112_9_gram276_run0_eq

private def box12112_9_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram276_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram276_left : Option (Grid 12) := box12112_9_gram276_leftRows.map Grid.ofRows
private theorem box12112_9_gram276_left_eq : splitChild? row12112Orientation.signs box12112_9_gram276_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram276_left := by decide +kernel

private def box12112_9_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram276_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram276_right : Option (Grid 12) := box12112_9_gram276_rightRows.map Grid.ofRows
private theorem box12112_9_gram276_right_eq : splitChild? row12112Orientation.signs box12112_9_gram276_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram276_right := by decide +kernel

private theorem box12112_9_gram277_run : box12112_9_gram276_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram276_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram276_left

private def box12112_9_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram276_left 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram277_left : Option (Grid 12) := box12112_9_gram277_leftRows.map Grid.ofRows
private theorem box12112_9_gram277_left_eq : splitChild? row12112Orientation.signs box12112_9_gram276_left 0 0 2 3 (67812846007020) false = box12112_9_gram277_left := by decide +kernel

private def box12112_9_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram276_left 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram277_right : Option (Grid 12) := box12112_9_gram277_rightRows.map Grid.ofRows
private theorem box12112_9_gram277_right_eq : splitChild? row12112Orientation.signs box12112_9_gram276_left 0 0 2 3 (67812846007020) true = box12112_9_gram277_right := by decide +kernel

private def box12112_9_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram277_left.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b276b165768386327283865265328132613251322130))).map Grid.toRows)
private def box12112_9_gram278_run0 : Option (Grid 12) := box12112_9_gram278_run0Rows.map Grid.ofRows
private theorem box12112_9_gram278_run0_eq : (box12112_9_gram277_left.bind (run row12112Orientation.signs 32 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b276b165768386327283865265328132613251322130)) = box12112_9_gram278_run0 := by decide +kernel

private def box12112_9_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram278_run0.bind (run row12112Orientation.signs 4 0xb38776b3b873b832))).map Grid.toRows)
private def box12112_9_gram278_run32 : Option (Grid 12) := box12112_9_gram278_run32Rows.map Grid.ofRows
private theorem box12112_9_gram278_run32_eq : (box12112_9_gram278_run0.bind (run row12112Orientation.signs 4 0xb38776b3b873b832)) = box12112_9_gram278_run32 := by decide +kernel

private theorem box12112_9_gram278_run : box12112_9_gram277_left.bind (run row12112Orientation.signs 36 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b276b165768386327283865265328132613251322130) = box12112_9_gram278_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b276b165768386327283865265328132613251322130 box12112_9_gram278_run0_eq (box12112_9_gram278_run32_eq)

private def box12112_9_gram278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram278_run32 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram278_left : Option (Grid 12) := box12112_9_gram278_leftRows.map Grid.ofRows
private theorem box12112_9_gram278_left_eq : splitChild? row12112Orientation.signs box12112_9_gram278_run32 0 0 3 6 (-23039055209433) false = box12112_9_gram278_left := by decide +kernel

private def box12112_9_gram278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram278_run32 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram278_right : Option (Grid 12) := box12112_9_gram278_rightRows.map Grid.ofRows
private theorem box12112_9_gram278_right_eq : splitChild? row12112Orientation.signs box12112_9_gram278_run32 0 0 3 6 (-23039055209433) true = box12112_9_gram278_right := by decide +kernel

private def box12112_9_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram278_left.bind (run row12112Orientation.signs 18 0xb1a5a194b56391826532b1325132b387538692868673b8326532538686b376b3b873b263))).map Grid.toRows)
private def box12112_9_gram279_run0 : Option (Grid 12) := box12112_9_gram279_run0Rows.map Grid.ofRows
private theorem box12112_9_gram279_run0_eq : (box12112_9_gram278_left.bind (run row12112Orientation.signs 18 0xb1a5a194b56391826532b1325132b387538692868673b8326532538686b376b3b873b263)) = box12112_9_gram279_run0 := by decide +kernel

private theorem box12112_9_gram279_run : box12112_9_gram278_left.bind (run row12112Orientation.signs 18 0xb1a5a194b56391826532b1325132b387538692868673b8326532538686b376b3b873b263) = box12112_9_gram279_run0 :=
  box12112_9_gram279_run0_eq

def box12112_9_gram279 : Tree 12 := .close 18 0xb1a5a194b56391826532b1325132b387538692868673b8326532538686b376b3b873b263
private theorem box12112_9_gram279_checked : box12112_9_gram279.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram278_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram279_run (by decide +kernel)

private def box12112_9_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram278_right.bind (run row12112Orientation.signs 19 0xb1a5a194b5639182a1526532b1325132a2b8b38753869286a8b58673b863b563b26386326532))).map Grid.toRows)
private def box12112_9_gram280_run0 : Option (Grid 12) := box12112_9_gram280_run0Rows.map Grid.ofRows
private theorem box12112_9_gram280_run0_eq : (box12112_9_gram278_right.bind (run row12112Orientation.signs 19 0xb1a5a194b5639182a1526532b1325132a2b8b38753869286a8b58673b863b563b26386326532)) = box12112_9_gram280_run0 := by decide +kernel

private theorem box12112_9_gram280_run : box12112_9_gram278_right.bind (run row12112Orientation.signs 19 0xb1a5a194b5639182a1526532b1325132a2b8b38753869286a8b58673b863b563b26386326532) = box12112_9_gram280_run0 :=
  box12112_9_gram280_run0_eq

def box12112_9_gram280 : Tree 12 := .close 19 0xb1a5a194b5639182a1526532b1325132a2b8b38753869286a8b58673b863b563b26386326532
private theorem box12112_9_gram280_checked : box12112_9_gram280.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram278_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram280_run (by decide +kernel)

def box12112_9_gram278 : Tree 12 := .split 36 0xb38776b3b873b832b387b873b263b832b387b873b263b832b387b873b263b832b387b832b873b263b372b263b372b263b372b276b165768386327283865265328132613251322130 3 6 (-23039055209433) box12112_9_gram279 box12112_9_gram280
private theorem box12112_9_gram278_checked : box12112_9_gram278.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram277_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram278_run box12112_9_gram278_left_eq box12112_9_gram278_right_eq box12112_9_gram279_checked box12112_9_gram280_checked

private def box12112_9_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram277_right.bind (run row12112Orientation.signs 7 0x92717283b2638152813251322130))).map Grid.toRows)
private def box12112_9_gram281_run0 : Option (Grid 12) := box12112_9_gram281_run0Rows.map Grid.ofRows
private theorem box12112_9_gram281_run0_eq : (box12112_9_gram277_right.bind (run row12112Orientation.signs 7 0x92717283b2638152813251322130)) = box12112_9_gram281_run0 := by decide +kernel

private theorem box12112_9_gram281_run : box12112_9_gram277_right.bind (run row12112Orientation.signs 7 0x92717283b2638152813251322130) = box12112_9_gram281_run0 :=
  box12112_9_gram281_run0_eq

private def box12112_9_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram281_run0 0 0 3 6 (-23039055209433) false).map Grid.toRows)
private def box12112_9_gram281_left : Option (Grid 12) := box12112_9_gram281_leftRows.map Grid.ofRows
private theorem box12112_9_gram281_left_eq : splitChild? row12112Orientation.signs box12112_9_gram281_run0 0 0 3 6 (-23039055209433) false = box12112_9_gram281_left := by decide +kernel

private def box12112_9_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram281_run0 0 0 3 6 (-23039055209433) true).map Grid.toRows)
private def box12112_9_gram281_right : Option (Grid 12) := box12112_9_gram281_rightRows.map Grid.ofRows
private theorem box12112_9_gram281_right_eq : splitChild? row12112Orientation.signs box12112_9_gram281_run0 0 0 3 6 (-23039055209433) true = box12112_9_gram281_right := by decide +kernel

private def box12112_9_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram281_left.bind (run row12112Orientation.signs 32 0x9063936292868690906393629286869080638690806386908063869080638690806390718690918281329071902186738173763271327032b165728391837263906393628632653261326032))).map Grid.toRows)
private def box12112_9_gram282_run0 : Option (Grid 12) := box12112_9_gram282_run0Rows.map Grid.ofRows
private theorem box12112_9_gram282_run0_eq : (box12112_9_gram281_left.bind (run row12112Orientation.signs 32 0x9063936292868690906393629286869080638690806386908063869080638690806390718690918281329071902186738173763271327032b165728391837263906393628632653261326032)) = box12112_9_gram282_run0 := by decide +kernel

private def box12112_9_gram282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram282_run0.bind (run row12112Orientation.signs 6 0x906393629286869090639362))).map Grid.toRows)
private def box12112_9_gram282_run32 : Option (Grid 12) := box12112_9_gram282_run32Rows.map Grid.ofRows
private theorem box12112_9_gram282_run32_eq : (box12112_9_gram282_run0.bind (run row12112Orientation.signs 6 0x906393629286869090639362)) = box12112_9_gram282_run32 := by decide +kernel

private theorem box12112_9_gram282_run : box12112_9_gram281_left.bind (run row12112Orientation.signs 38 0x9063936292868690906393629286869080638690806386908063869080638690806390718690918281329071902186738173763271327032b165728391837263906393628632653261326032) = box12112_9_gram282_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x9063936292868690906393629286869080638690806386908063869080638690806390718690918281329071902186738173763271327032b165728391837263906393628632653261326032 box12112_9_gram282_run0_eq (box12112_9_gram282_run32_eq)

private def box12112_9_gram282_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram282_run32 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram282_left : Option (Grid 12) := box12112_9_gram282_leftRows.map Grid.ofRows
private theorem box12112_9_gram282_left_eq : splitChild? row12112Orientation.signs box12112_9_gram282_run32 0 0 2 8 (-100340092529788) false = box12112_9_gram282_left := by decide +kernel

private def box12112_9_gram282_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram282_run32 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram282_right : Option (Grid 12) := box12112_9_gram282_rightRows.map Grid.ofRows
private theorem box12112_9_gram282_right_eq : splitChild? row12112Orientation.signs box12112_9_gram282_run32 0 0 2 8 (-100340092529788) true = box12112_9_gram282_right := by decide +kernel

private def box12112_9_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram282_left.bind (run row12112Orientation.signs 24 0xb1a5a1949183b5635163659295825382b372b1729562927132616321619893869286b276768372837183863281328690))).map Grid.toRows)
private def box12112_9_gram283_run0 : Option (Grid 12) := box12112_9_gram283_run0Rows.map Grid.ofRows
private theorem box12112_9_gram283_run0_eq : (box12112_9_gram282_left.bind (run row12112Orientation.signs 24 0xb1a5a1949183b5635163659295825382b372b1729562927132616321619893869286b276768372837183863281328690)) = box12112_9_gram283_run0 := by decide +kernel

private theorem box12112_9_gram283_run : box12112_9_gram282_left.bind (run row12112Orientation.signs 24 0xb1a5a1949183b5635163659295825382b372b1729562927132616321619893869286b276768372837183863281328690) = box12112_9_gram283_run0 :=
  box12112_9_gram283_run0_eq

def box12112_9_gram283 : Tree 12 := .close 24 0xb1a5a1949183b5635163659295825382b372b1729562927132616321619893869286b276768372837183863281328690
private theorem box12112_9_gram283_checked : box12112_9_gram283.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram282_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram283_run (by decide +kernel)

private def box12112_9_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram282_right.bind (run row12112Orientation.signs 24 0x321021b7b1a5a194b563b263a9829182b3729271a2519286b276a194768372837183b263658253829182518286328132))).map Grid.toRows)
private def box12112_9_gram284_run0 : Option (Grid 12) := box12112_9_gram284_run0Rows.map Grid.ofRows
private theorem box12112_9_gram284_run0_eq : (box12112_9_gram282_right.bind (run row12112Orientation.signs 24 0x321021b7b1a5a194b563b263a9829182b3729271a2519286b276a194768372837183b263658253829182518286328132)) = box12112_9_gram284_run0 := by decide +kernel

private theorem box12112_9_gram284_run : box12112_9_gram282_right.bind (run row12112Orientation.signs 24 0x321021b7b1a5a194b563b263a9829182b3729271a2519286b276a194768372837183b263658253829182518286328132) = box12112_9_gram284_run0 :=
  box12112_9_gram284_run0_eq

def box12112_9_gram284 : Tree 12 := .close 24 0x321021b7b1a5a194b563b263a9829182b3729271a2519286b276a194768372837183b263658253829182518286328132
private theorem box12112_9_gram284_checked : box12112_9_gram284.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram282_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram284_run (by decide +kernel)

def box12112_9_gram282 : Tree 12 := .split 38 0x9063936292868690906393629286869080638690806386908063869080638690806390718690918281329071902186738173763271327032b165728391837263906393628632653261326032 2 8 (-100340092529788) box12112_9_gram283 box12112_9_gram284
private theorem box12112_9_gram282_checked : box12112_9_gram282.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram281_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram282_run box12112_9_gram282_left_eq box12112_9_gram282_right_eq box12112_9_gram283_checked box12112_9_gram284_checked

private def box12112_9_gram285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram281_right.bind (run row12112Orientation.signs 8 0x90217263906393628652653261326032))).map Grid.toRows)
private def box12112_9_gram285_run0 : Option (Grid 12) := box12112_9_gram285_run0Rows.map Grid.ofRows
private theorem box12112_9_gram285_run0_eq : (box12112_9_gram281_right.bind (run row12112Orientation.signs 8 0x90217263906393628652653261326032)) = box12112_9_gram285_run0 := by decide +kernel

private theorem box12112_9_gram285_run : box12112_9_gram281_right.bind (run row12112Orientation.signs 8 0x90217263906393628652653261326032) = box12112_9_gram285_run0 :=
  box12112_9_gram285_run0_eq

private def box12112_9_gram285_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram285_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram285_left : Option (Grid 12) := box12112_9_gram285_leftRows.map Grid.ofRows
private theorem box12112_9_gram285_left_eq : splitChild? row12112Orientation.signs box12112_9_gram285_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram285_left := by decide +kernel

private def box12112_9_gram285_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram285_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram285_right : Option (Grid 12) := box12112_9_gram285_rightRows.map Grid.ofRows
private theorem box12112_9_gram285_right_eq : splitChild? row12112Orientation.signs box12112_9_gram285_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram285_right := by decide +kernel

private def box12112_9_gram286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram285_left.bind (run row12112Orientation.signs 32 0xb182b872b172b86272b1b2718690b1a5a194b563b263658291829082b372905286909286b2638063a9829582b372863292719071a821b276b1658673763271327032a251a19476837283538291825182508286328132))).map Grid.toRows)
private def box12112_9_gram286_run0 : Option (Grid 12) := box12112_9_gram286_run0Rows.map Grid.ofRows
private theorem box12112_9_gram286_run0_eq : (box12112_9_gram285_left.bind (run row12112Orientation.signs 32 0xb182b872b172b86272b1b2718690b1a5a194b563b263658291829082b372905286909286b2638063a9829582b372863292719071a821b276b1658673763271327032a251a19476837283538291825182508286328132)) = box12112_9_gram286_run0 := by decide +kernel

private def box12112_9_gram286_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram286_run0.bind (run row12112Orientation.signs 11 0xb182b872b172b86272b1b2718690b1a5a194b563b263))).map Grid.toRows)
private def box12112_9_gram286_run32 : Option (Grid 12) := box12112_9_gram286_run32Rows.map Grid.ofRows
private theorem box12112_9_gram286_run32_eq : (box12112_9_gram286_run0.bind (run row12112Orientation.signs 11 0xb182b872b172b86272b1b2718690b1a5a194b563b263)) = box12112_9_gram286_run32 := by decide +kernel

private theorem box12112_9_gram286_run : box12112_9_gram285_left.bind (run row12112Orientation.signs 43 0xb182b872b172b86272b1b2718690b1a5a194b563b263658291829082b372905286909286b2638063a9829582b372863292719071a821b276b1658673763271327032a251a19476837283538291825182508286328132) = box12112_9_gram286_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0xb182b872b172b86272b1b2718690b1a5a194b563b263658291829082b372905286909286b2638063a9829582b372863292719071a821b276b1658673763271327032a251a19476837283538291825182508286328132 box12112_9_gram286_run0_eq (box12112_9_gram286_run32_eq)

def box12112_9_gram286 : Tree 12 := .close 43 0xb182b872b172b86272b1b2718690b1a5a194b563b263658291829082b372905286909286b2638063a9829582b372863292719071a821b276b1658673763271327032a251a19476837283538291825182508286328132
private theorem box12112_9_gram286_checked : box12112_9_gram286.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram285_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram286_run (by decide +kernel)

private def box12112_9_gram287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram285_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276b165a19476837283718365829182518286328132))).map Grid.toRows)
private def box12112_9_gram287_run0 : Option (Grid 12) := box12112_9_gram287_run0Rows.map Grid.ofRows
private theorem box12112_9_gram287_run0_eq : (box12112_9_gram285_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276b165a19476837283718365829182518286328132)) = box12112_9_gram287_run0 := by decide +kernel

private theorem box12112_9_gram287_run : box12112_9_gram285_right.bind (run row12112Orientation.signs 16 0x21b7b1a5b563b263b372b276b165a19476837283718365829182518286328132) = box12112_9_gram287_run0 :=
  box12112_9_gram287_run0_eq

def box12112_9_gram287 : Tree 12 := .close 16 0x21b7b1a5b563b263b372b276b165a19476837283718365829182518286328132
private theorem box12112_9_gram287_checked : box12112_9_gram287.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram285_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram287_run (by decide +kernel)

def box12112_9_gram285 : Tree 12 := .split 8 0x90217263906393628652653261326032 2 8 (-100340092529788) box12112_9_gram286 box12112_9_gram287
private theorem box12112_9_gram285_checked : box12112_9_gram285.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram281_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram285_run box12112_9_gram285_left_eq box12112_9_gram285_right_eq box12112_9_gram286_checked box12112_9_gram287_checked

def box12112_9_gram281 : Tree 12 := .split 7 0x92717283b2638152813251322130 3 6 (-23039055209433) box12112_9_gram282 box12112_9_gram285
private theorem box12112_9_gram281_checked : box12112_9_gram281.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram277_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram281_run box12112_9_gram281_left_eq box12112_9_gram281_right_eq box12112_9_gram282_checked box12112_9_gram285_checked

def box12112_9_gram277 : Tree 12 := .split 0 0x0 2 3 (67812846007020) box12112_9_gram278 box12112_9_gram281
private theorem box12112_9_gram277_checked : box12112_9_gram277.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram276_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram277_run box12112_9_gram277_left_eq box12112_9_gram277_right_eq box12112_9_gram278_checked box12112_9_gram281_checked

private def box12112_9_gram288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram276_right.bind (run row12112Orientation.signs 3 0x768386328652))).map Grid.toRows)
private def box12112_9_gram288_run0 : Option (Grid 12) := box12112_9_gram288_run0Rows.map Grid.ofRows
private theorem box12112_9_gram288_run0_eq : (box12112_9_gram276_right.bind (run row12112Orientation.signs 3 0x768386328652)) = box12112_9_gram288_run0 := by decide +kernel

private theorem box12112_9_gram288_run : box12112_9_gram276_right.bind (run row12112Orientation.signs 3 0x768386328652) = box12112_9_gram288_run0 :=
  box12112_9_gram288_run0_eq

private def box12112_9_gram288_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram288_run0 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram288_left : Option (Grid 12) := box12112_9_gram288_leftRows.map Grid.ofRows
private theorem box12112_9_gram288_left_eq : splitChild? row12112Orientation.signs box12112_9_gram288_run0 0 0 2 3 (67812846007020) false = box12112_9_gram288_left := by decide +kernel

private def box12112_9_gram288_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram288_run0 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram288_right : Option (Grid 12) := box12112_9_gram288_rightRows.map Grid.ofRows
private theorem box12112_9_gram288_right_eq : splitChild? row12112Orientation.signs box12112_9_gram288_run0 0 0 2 3 (67812846007020) true = box12112_9_gram288_right := by decide +kernel

private def box12112_9_gram289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram288_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132))).map Grid.toRows)
private def box12112_9_gram289_run0 : Option (Grid 12) := box12112_9_gram289_run0Rows.map Grid.ofRows
private theorem box12112_9_gram289_run0_eq : (box12112_9_gram288_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132)) = box12112_9_gram289_run0 := by decide +kernel

private theorem box12112_9_gram289_run : box12112_9_gram288_left.bind (run row12112Orientation.signs 10 0x4321439842859362846142109286863281326132) = box12112_9_gram289_run0 :=
  box12112_9_gram289_run0_eq

def box12112_9_gram289 : Tree 12 := .close 10 0x4321439842859362846142109286863281326132
private theorem box12112_9_gram289_checked : box12112_9_gram289.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram288_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram289_run (by decide +kernel)

private def box12112_9_gram290_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram288_right.bind (run row12112Orientation.signs 32 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3726532b2767283b26353825182b1628132613251322130))).map Grid.toRows)
private def box12112_9_gram290_run0 : Option (Grid 12) := box12112_9_gram290_run0Rows.map Grid.ofRows
private theorem box12112_9_gram290_run0_eq : (box12112_9_gram288_right.bind (run row12112Orientation.signs 32 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3726532b2767283b26353825182b1628132613251322130)) = box12112_9_gram290_run0 := by decide +kernel

private def box12112_9_gram290_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram290_run0.bind (run row12112Orientation.signs 16 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873))).map Grid.toRows)
private def box12112_9_gram290_run32 : Option (Grid 12) := box12112_9_gram290_run32Rows.map Grid.ofRows
private theorem box12112_9_gram290_run32_eq : (box12112_9_gram290_run0.bind (run row12112Orientation.signs 16 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873)) = box12112_9_gram290_run32 := by decide +kernel

private theorem box12112_9_gram290_run : box12112_9_gram288_right.bind (run row12112Orientation.signs 48 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3726532b2767283b26353825182b1628132613251322130) = box12112_9_gram290_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3726532b2767283b26353825182b1628132613251322130 box12112_9_gram290_run0_eq (box12112_9_gram290_run32_eq)

def box12112_9_gram290 : Tree 12 := .close 48 0xb1a5a194b5639182b132b387928686b3b873b263b387b873b832b263b387b873b832b387b873b263b832b387b873b863b263b387b873b863b387b873b863b387b873b863b372b263b3726532b2767283b26353825182b1628132613251322130
private theorem box12112_9_gram290_checked : box12112_9_gram290.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram288_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram290_run (by decide +kernel)

def box12112_9_gram288 : Tree 12 := .split 3 0x768386328652 2 3 (67812846007020) box12112_9_gram289 box12112_9_gram290
private theorem box12112_9_gram288_checked : box12112_9_gram288.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram276_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram288_run box12112_9_gram288_left_eq box12112_9_gram288_right_eq box12112_9_gram289_checked box12112_9_gram290_checked

def box12112_9_gram276 : Tree 12 := .split 1 0x7263 2 8 (-88640651402745) box12112_9_gram277 box12112_9_gram288
private theorem box12112_9_gram276_checked : box12112_9_gram276.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram275_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram276_run box12112_9_gram276_left_eq box12112_9_gram276_right_eq box12112_9_gram277_checked box12112_9_gram288_checked

private def box12112_9_gram291_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram275_right.bind (run row12112Orientation.signs 2 0x76836532))).map Grid.toRows)
private def box12112_9_gram291_run0 : Option (Grid 12) := box12112_9_gram291_run0Rows.map Grid.ofRows
private theorem box12112_9_gram291_run0_eq : (box12112_9_gram275_right.bind (run row12112Orientation.signs 2 0x76836532)) = box12112_9_gram291_run0 := by decide +kernel

private theorem box12112_9_gram291_run : box12112_9_gram275_right.bind (run row12112Orientation.signs 2 0x76836532) = box12112_9_gram291_run0 :=
  box12112_9_gram291_run0_eq

private def box12112_9_gram291_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram291_run0 0 0 2 8 (-88640651402745) false).map Grid.toRows)
private def box12112_9_gram291_left : Option (Grid 12) := box12112_9_gram291_leftRows.map Grid.ofRows
private theorem box12112_9_gram291_left_eq : splitChild? row12112Orientation.signs box12112_9_gram291_run0 0 0 2 8 (-88640651402745) false = box12112_9_gram291_left := by decide +kernel

private def box12112_9_gram291_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram291_run0 0 0 2 8 (-88640651402745) true).map Grid.toRows)
private def box12112_9_gram291_right : Option (Grid 12) := box12112_9_gram291_rightRows.map Grid.ofRows
private theorem box12112_9_gram291_right_eq : splitChild? row12112Orientation.signs box12112_9_gram291_run0 0 0 2 8 (-88640651402745) true = box12112_9_gram291_right := by decide +kernel

private theorem box12112_9_gram292_run : box12112_9_gram291_left.bind (run row12112Orientation.signs 0 0x0) = box12112_9_gram291_left :=
  run_from_zero row12112Orientation.signs 0 box12112_9_gram291_left

private def box12112_9_gram292_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram291_left 0 0 2 3 (67812846007020) false).map Grid.toRows)
private def box12112_9_gram292_left : Option (Grid 12) := box12112_9_gram292_leftRows.map Grid.ofRows
private theorem box12112_9_gram292_left_eq : splitChild? row12112Orientation.signs box12112_9_gram291_left 0 0 2 3 (67812846007020) false = box12112_9_gram292_left := by decide +kernel

private def box12112_9_gram292_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram291_left 0 0 2 3 (67812846007020) true).map Grid.toRows)
private def box12112_9_gram292_right : Option (Grid 12) := box12112_9_gram292_rightRows.map Grid.ofRows
private theorem box12112_9_gram292_right_eq : splitChild? row12112Orientation.signs box12112_9_gram291_left 0 0 2 3 (67812846007020) true = box12112_9_gram292_right := by decide +kernel

private def box12112_9_gram293_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram292_left.bind (run row12112Orientation.signs 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b263b372b16286327283b26372638652653261322130))).map Grid.toRows)
private def box12112_9_gram293_run0 : Option (Grid 12) := box12112_9_gram293_run0Rows.map Grid.ofRows
private theorem box12112_9_gram293_run0_eq : (box12112_9_gram292_left.bind (run row12112Orientation.signs 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b263b372b16286327283b26372638652653261322130)) = box12112_9_gram293_run0 := by decide +kernel

private theorem box12112_9_gram293_run : box12112_9_gram292_left.bind (run row12112Orientation.signs 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b263b372b16286327283b26372638652653261322130) = box12112_9_gram293_run0 :=
  box12112_9_gram293_run0_eq

def box12112_9_gram293 : Tree 12 := .close 24 0xb273b321b1a5b563b2636532b1325132b3875386b873b863b372b263b372b16286327283b26372638652653261322130
private theorem box12112_9_gram293_checked : box12112_9_gram293.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram292_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram293_run (by decide +kernel)

private def box12112_9_gram294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram292_right.bind (run row12112Orientation.signs 7 0x9271728386528152813251322130))).map Grid.toRows)
private def box12112_9_gram294_run0 : Option (Grid 12) := box12112_9_gram294_run0Rows.map Grid.ofRows
private theorem box12112_9_gram294_run0_eq : (box12112_9_gram292_right.bind (run row12112Orientation.signs 7 0x9271728386528152813251322130)) = box12112_9_gram294_run0 := by decide +kernel

private theorem box12112_9_gram294_run : box12112_9_gram292_right.bind (run row12112Orientation.signs 7 0x9271728386528152813251322130) = box12112_9_gram294_run0 :=
  box12112_9_gram294_run0_eq

private def box12112_9_gram294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram294_run0 0 0 3 6 (1031904567684) false).map Grid.toRows)
private def box12112_9_gram294_left : Option (Grid 12) := box12112_9_gram294_leftRows.map Grid.ofRows
private theorem box12112_9_gram294_left_eq : splitChild? row12112Orientation.signs box12112_9_gram294_run0 0 0 3 6 (1031904567684) false = box12112_9_gram294_left := by decide +kernel

private def box12112_9_gram294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram294_run0 0 0 3 6 (1031904567684) true).map Grid.toRows)
private def box12112_9_gram294_right : Option (Grid 12) := box12112_9_gram294_rightRows.map Grid.ofRows
private theorem box12112_9_gram294_right_eq : splitChild? row12112Orientation.signs box12112_9_gram294_run0 0 0 3 6 (1031904567684) true = box12112_9_gram294_right := by decide +kernel

private def box12112_9_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram294_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b3727283726376838690907190217063b16276839183b26390639362653261326032))).map Grid.toRows)
private def box12112_9_gram295_run0 : Option (Grid 12) := box12112_9_gram295_run0Rows.map Grid.ofRows
private theorem box12112_9_gram295_run0_eq : (box12112_9_gram294_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b3727283726376838690907190217063b16276839183b26390639362653261326032)) = box12112_9_gram295_run0 := by decide +kernel

private theorem box12112_9_gram295_run : box12112_9_gram294_left.bind (run row12112Orientation.signs 26 0xb263b372b263b372b263b372b263b372b263b3727283726376838690907190217063b16276839183b26390639362653261326032) = box12112_9_gram295_run0 :=
  box12112_9_gram295_run0_eq

private def box12112_9_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram295_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram295_left : Option (Grid 12) := box12112_9_gram295_leftRows.map Grid.ofRows
private theorem box12112_9_gram295_left_eq : splitChild? row12112Orientation.signs box12112_9_gram295_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram295_left := by decide +kernel

private def box12112_9_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram295_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram295_right : Option (Grid 12) := box12112_9_gram295_rightRows.map Grid.ofRows
private theorem box12112_9_gram295_right_eq : splitChild? row12112Orientation.signs box12112_9_gram295_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram295_right := by decide +kernel

private def box12112_9_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram295_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132))).map Grid.toRows)
private def box12112_9_gram296_run0 : Option (Grid 12) := box12112_9_gram296_run0Rows.map Grid.ofRows
private theorem box12112_9_gram296_run0_eq : (box12112_9_gram295_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132)) = box12112_9_gram296_run0 := by decide +kernel

private theorem box12112_9_gram296_run : box12112_9_gram295_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132) = box12112_9_gram296_run0 :=
  box12112_9_gram296_run0_eq

def box12112_9_gram296 : Tree 12 := .close 13 0x21b7b1a5a19472837183b563b263658291825182b37286328132
private theorem box12112_9_gram296_checked : box12112_9_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram295_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram296_run (by decide +kernel)

private def box12112_9_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram295_right.bind (run row12112Orientation.signs 9 0x21b7b1a5a19472837183b563918251828132))).map Grid.toRows)
private def box12112_9_gram297_run0 : Option (Grid 12) := box12112_9_gram297_run0Rows.map Grid.ofRows
private theorem box12112_9_gram297_run0_eq : (box12112_9_gram295_right.bind (run row12112Orientation.signs 9 0x21b7b1a5a19472837183b563918251828132)) = box12112_9_gram297_run0 := by decide +kernel

private theorem box12112_9_gram297_run : box12112_9_gram295_right.bind (run row12112Orientation.signs 9 0x21b7b1a5a19472837183b563918251828132) = box12112_9_gram297_run0 :=
  box12112_9_gram297_run0_eq

def box12112_9_gram297 : Tree 12 := .close 9 0x21b7b1a5a19472837183b563918251828132
private theorem box12112_9_gram297_checked : box12112_9_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram295_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram297_run (by decide +kernel)

def box12112_9_gram295 : Tree 12 := .split 26 0xb263b372b263b372b263b372b263b372b263b3727283726376838690907190217063b16276839183b26390639362653261326032 2 8 (-100340092529788) box12112_9_gram296 box12112_9_gram297
private theorem box12112_9_gram295_checked : box12112_9_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram294_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram295_run box12112_9_gram295_left_eq box12112_9_gram295_right_eq box12112_9_gram296_checked box12112_9_gram297_checked

private def box12112_9_gram298_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram294_right.bind (run row12112Orientation.signs 26 0x7263b37276b3b263b372b263b372b263b372b263b3727283726376838690907190219183b26370639362b1629062653261326032))).map Grid.toRows)
private def box12112_9_gram298_run0 : Option (Grid 12) := box12112_9_gram298_run0Rows.map Grid.ofRows
private theorem box12112_9_gram298_run0_eq : (box12112_9_gram294_right.bind (run row12112Orientation.signs 26 0x7263b37276b3b263b372b263b372b263b372b263b3727283726376838690907190219183b26370639362b1629062653261326032)) = box12112_9_gram298_run0 := by decide +kernel

private theorem box12112_9_gram298_run : box12112_9_gram294_right.bind (run row12112Orientation.signs 26 0x7263b37276b3b263b372b263b372b263b372b263b3727283726376838690907190219183b26370639362b1629062653261326032) = box12112_9_gram298_run0 :=
  box12112_9_gram298_run0_eq

private def box12112_9_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram298_run0 0 0 2 8 (-100340092529788) false).map Grid.toRows)
private def box12112_9_gram298_left : Option (Grid 12) := box12112_9_gram298_leftRows.map Grid.ofRows
private theorem box12112_9_gram298_left_eq : splitChild? row12112Orientation.signs box12112_9_gram298_run0 0 0 2 8 (-100340092529788) false = box12112_9_gram298_left := by decide +kernel

private def box12112_9_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram298_run0 0 0 2 8 (-100340092529788) true).map Grid.toRows)
private def box12112_9_gram298_right : Option (Grid 12) := box12112_9_gram298_rightRows.map Grid.ofRows
private theorem box12112_9_gram298_right_eq : splitChild? row12112Orientation.signs box12112_9_gram298_run0 0 0 2 8 (-100340092529788) true = box12112_9_gram298_right := by decide +kernel

private def box12112_9_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram298_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132))).map Grid.toRows)
private def box12112_9_gram299_run0 : Option (Grid 12) := box12112_9_gram299_run0Rows.map Grid.ofRows
private theorem box12112_9_gram299_run0_eq : (box12112_9_gram298_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132)) = box12112_9_gram299_run0 := by decide +kernel

private theorem box12112_9_gram299_run : box12112_9_gram298_left.bind (run row12112Orientation.signs 8 0x21b7b1a5a1947183b563918251828132) = box12112_9_gram299_run0 :=
  box12112_9_gram299_run0_eq

def box12112_9_gram299 : Tree 12 := .close 8 0x21b7b1a5a1947183b563918251828132
private theorem box12112_9_gram299_checked : box12112_9_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram298_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram299_run (by decide +kernel)

private def box12112_9_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram298_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3728632b1328132))).map Grid.toRows)
private def box12112_9_gram300_run0 : Option (Grid 12) := box12112_9_gram300_run0Rows.map Grid.ofRows
private theorem box12112_9_gram300_run0_eq : (box12112_9_gram298_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3728632b1328132)) = box12112_9_gram300_run0 := by decide +kernel

private theorem box12112_9_gram300_run : box12112_9_gram298_right.bind (run row12112Orientation.signs 11 0xb1a5a194b5636582538291825182b3728632b1328132) = box12112_9_gram300_run0 :=
  box12112_9_gram300_run0_eq

def box12112_9_gram300 : Tree 12 := .close 11 0xb1a5a194b5636582538291825182b3728632b1328132
private theorem box12112_9_gram300_checked : box12112_9_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram298_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram300_run (by decide +kernel)

def box12112_9_gram298 : Tree 12 := .split 26 0x7263b37276b3b263b372b263b372b263b372b263b3727283726376838690907190219183b26370639362b1629062653261326032 2 8 (-100340092529788) box12112_9_gram299 box12112_9_gram300
private theorem box12112_9_gram298_checked : box12112_9_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram294_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram298_run box12112_9_gram298_left_eq box12112_9_gram298_right_eq box12112_9_gram299_checked box12112_9_gram300_checked

def box12112_9_gram294 : Tree 12 := .split 7 0x9271728386528152813251322130 3 6 (1031904567684) box12112_9_gram295 box12112_9_gram298
private theorem box12112_9_gram294_checked : box12112_9_gram294.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram292_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram294_run box12112_9_gram294_left_eq box12112_9_gram294_right_eq box12112_9_gram295_checked box12112_9_gram298_checked

def box12112_9_gram292 : Tree 12 := .split 0 0x0 2 3 (67812846007020) box12112_9_gram293 box12112_9_gram294
private theorem box12112_9_gram292_checked : box12112_9_gram292.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram291_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram292_run box12112_9_gram292_left_eq box12112_9_gram292_right_eq box12112_9_gram293_checked box12112_9_gram294_checked

private def box12112_9_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram291_right.bind (run row12112Orientation.signs 32 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8b3875386a8b5b873b863b563b263816380636082a0526532b3875386b873b8638063608250826532b3875386b873b863b3767683806365826182863286528132))).map Grid.toRows)
private def box12112_9_gram301_run0 : Option (Grid 12) := box12112_9_gram301_run0Rows.map Grid.ofRows
private theorem box12112_9_gram301_run0_eq : (box12112_9_gram291_right.bind (run row12112Orientation.signs 32 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8b3875386a8b5b873b863b563b263816380636082a0526532b3875386b873b8638063608250826532b3875386b873b863b3767683806365826182863286528132)) = box12112_9_gram301_run0 := by decide +kernel

private def box12112_9_gram301_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram301_run0.bind (run row12112Orientation.signs 32 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8))).map Grid.toRows)
private def box12112_9_gram301_run32 : Option (Grid 12) := box12112_9_gram301_run32Rows.map Grid.ofRows
private theorem box12112_9_gram301_run32_eq : (box12112_9_gram301_run0.bind (run row12112Orientation.signs 32 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8)) = box12112_9_gram301_run32 := by decide +kernel

private def box12112_9_gram301_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram301_run32.bind (run row12112Orientation.signs 4 0x321032b8218661a4))).map Grid.toRows)
private def box12112_9_gram301_run64 : Option (Grid 12) := box12112_9_gram301_run64Rows.map Grid.ofRows
private theorem box12112_9_gram301_run64_eq : (box12112_9_gram301_run32.bind (run row12112Orientation.signs 4 0x321032b8218661a4)) = box12112_9_gram301_run64 := by decide +kernel

private theorem box12112_9_gram301_run : box12112_9_gram291_right.bind (run row12112Orientation.signs 68 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8b3875386a8b5b873b863b563b263816380636082a0526532b3875386b873b8638063608250826532b3875386b873b863b3767683806365826182863286528132) = box12112_9_gram301_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8b3875386a8b5b873b863b563b263816380636082a0526532b3875386b873b8638063608250826532b3875386b873b863b3767683806365826182863286528132 box12112_9_gram301_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8 box12112_9_gram301_run32_eq (box12112_9_gram301_run64_eq))

def box12112_9_gram301 : Tree 12 := .close 68 0x321032b8218661a4a6b386b3b873b263a653a152b832653261302130a310a2b832b8a0b8b3875386a8b586b3b873b073b863b563b263b06380636082a1526532513270816480a2b8b3875386a8b5b873b863b563b263816380636082a0526532b3875386b873b8638063608250826532b3875386b873b863b3767683806365826182863286528132
private theorem box12112_9_gram301_checked : box12112_9_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram291_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram301_run (by decide +kernel)

def box12112_9_gram291 : Tree 12 := .split 2 0x76836532 2 8 (-88640651402745) box12112_9_gram292 box12112_9_gram301
private theorem box12112_9_gram291_checked : box12112_9_gram291.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram275_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram291_run box12112_9_gram291_left_eq box12112_9_gram291_right_eq box12112_9_gram292_checked box12112_9_gram301_checked

def box12112_9_gram275 : Tree 12 := .split 5 0x51205063653260322130 3 6 (-11003575320874) box12112_9_gram276 box12112_9_gram291
private theorem box12112_9_gram275_checked : box12112_9_gram275.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram269_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram275_run box12112_9_gram275_left_eq box12112_9_gram275_right_eq box12112_9_gram276_checked box12112_9_gram291_checked

def box12112_9_gram269 : Tree 12 := .split 0 0x0 2 3 (51356565551508) box12112_9_gram270 box12112_9_gram275
private theorem box12112_9_gram269_checked : box12112_9_gram269.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram268_left = true :=
  Tree.checkToFrom_split_eq box12112_9_gram269_run box12112_9_gram269_left_eq box12112_9_gram269_right_eq box12112_9_gram270_checked box12112_9_gram275_checked

private def box12112_9_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram268_right.bind (run row12112Orientation.signs 5 0x63823286865265324285))).map Grid.toRows)
private def box12112_9_gram302_run0 : Option (Grid 12) := box12112_9_gram302_run0Rows.map Grid.ofRows
private theorem box12112_9_gram302_run0_eq : (box12112_9_gram268_right.bind (run row12112Orientation.signs 5 0x63823286865265324285)) = box12112_9_gram302_run0 := by decide +kernel

private theorem box12112_9_gram302_run : box12112_9_gram268_right.bind (run row12112Orientation.signs 5 0x63823286865265324285) = box12112_9_gram302_run0 :=
  box12112_9_gram302_run0_eq

private def box12112_9_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram302_run0 0 0 2 3 (54779050772992) false).map Grid.toRows)
private def box12112_9_gram302_left : Option (Grid 12) := box12112_9_gram302_leftRows.map Grid.ofRows
private theorem box12112_9_gram302_left_eq : splitChild? row12112Orientation.signs box12112_9_gram302_run0 0 0 2 3 (54779050772992) false = box12112_9_gram302_left := by decide +kernel

private def box12112_9_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_9_gram302_run0 0 0 2 3 (54779050772992) true).map Grid.toRows)
private def box12112_9_gram302_right : Option (Grid 12) := box12112_9_gram302_rightRows.map Grid.ofRows
private theorem box12112_9_gram302_right_eq : splitChild? row12112Orientation.signs box12112_9_gram302_run0 0 0 2 3 (54779050772992) true = box12112_9_gram302_right := by decide +kernel

private def box12112_9_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram302_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_9_gram303_run0 : Option (Grid 12) := box12112_9_gram303_run0Rows.map Grid.ofRows
private theorem box12112_9_gram303_run0_eq : (box12112_9_gram302_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_9_gram303_run0 := by decide +kernel

private theorem box12112_9_gram303_run : box12112_9_gram302_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_9_gram303_run0 :=
  box12112_9_gram303_run0_eq

def box12112_9_gram303 : Tree 12 := .close 1 0x8632
private theorem box12112_9_gram303_checked : box12112_9_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram302_left = true :=
  Tree.checkToFrom_close_eq box12112_9_gram303_run (by decide +kernel)

private def box12112_9_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_9_gram302_right.bind (run row12112Orientation.signs 14 0x61949184918261828421648042109286826380636082863281322130))).map Grid.toRows)
private def box12112_9_gram304_run0 : Option (Grid 12) := box12112_9_gram304_run0Rows.map Grid.ofRows
private theorem box12112_9_gram304_run0_eq : (box12112_9_gram302_right.bind (run row12112Orientation.signs 14 0x61949184918261828421648042109286826380636082863281322130)) = box12112_9_gram304_run0 := by decide +kernel

private theorem box12112_9_gram304_run : box12112_9_gram302_right.bind (run row12112Orientation.signs 14 0x61949184918261828421648042109286826380636082863281322130) = box12112_9_gram304_run0 :=
  box12112_9_gram304_run0_eq

def box12112_9_gram304 : Tree 12 := .close 14 0x61949184918261828421648042109286826380636082863281322130
private theorem box12112_9_gram304_checked : box12112_9_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram302_right = true :=
  Tree.checkToFrom_close_eq box12112_9_gram304_run (by decide +kernel)

def box12112_9_gram302 : Tree 12 := .split 5 0x63823286865265324285 2 3 (54779050772992) box12112_9_gram303 box12112_9_gram304
private theorem box12112_9_gram302_checked : box12112_9_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram268_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram302_run box12112_9_gram302_left_eq box12112_9_gram302_right_eq box12112_9_gram303_checked box12112_9_gram304_checked

def box12112_9_gram268 : Tree 12 := .split 1 0x6130 2 8 (-65241769148658) box12112_9_gram269 box12112_9_gram302
theorem box12112_9_gram268_checked : box12112_9_gram268.checkToFrom row12112Orientation.signs (fun _ => false) box12112_9_gram218_right = true :=
  Tree.checkToFrom_split_eq box12112_9_gram268_run box12112_9_gram268_left_eq box12112_9_gram268_right_eq box12112_9_gram269_checked box12112_9_gram302_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
