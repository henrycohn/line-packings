module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5091Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5091 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5091_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5091Pattern row5091Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box5091_14_start : Option (Grid 12) := box5091_14_startRows.map Grid.ofRows
private theorem box5091_14_start_eq : (some (angleStart row5091Pattern row5091Cuts (208959985835573, 209329421742506))) = box5091_14_start := by decide +kernel

private def box5091_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_start.bind (run row5091Orientation.signs 7 0x4031213074835163657243815120))).map Grid.toRows)
private def box5091_14_gram0_run0 : Option (Grid 12) := box5091_14_gram0_run0Rows.map Grid.ofRows
private theorem box5091_14_gram0_run0_eq : (box5091_14_start.bind (run row5091Orientation.signs 7 0x4031213074835163657243815120)) = box5091_14_gram0_run0 := by decide +kernel

private theorem box5091_14_gram0_run : box5091_14_start.bind (run row5091Orientation.signs 7 0x4031213074835163657243815120) = box5091_14_gram0_run0 :=
  box5091_14_gram0_run0_eq

private def box5091_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram0_run0 0 0 6 7 (113881612623207) false).map Grid.toRows)
private def box5091_14_gram0_left : Option (Grid 12) := box5091_14_gram0_leftRows.map Grid.ofRows
private theorem box5091_14_gram0_left_eq : splitChild? row5091Orientation.signs box5091_14_gram0_run0 0 0 6 7 (113881612623207) false = box5091_14_gram0_left := by decide +kernel

private def box5091_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram0_run0 0 0 6 7 (113881612623207) true).map Grid.toRows)
private def box5091_14_gram0_right : Option (Grid 12) := box5091_14_gram0_rightRows.map Grid.ofRows
private theorem box5091_14_gram0_right_eq : splitChild? row5091Orientation.signs box5091_14_gram0_run0 0 0 6 7 (113881612623207) true = box5091_14_gram0_right := by decide +kernel

private def box5091_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram0_left.bind (run row5091Orientation.signs 8 0x6032321021303210426132612130321032612130321032612130326121303210))).map Grid.toRows)
private def box5091_14_gram1_run0 : Option (Grid 12) := box5091_14_gram1_run0Rows.map Grid.ofRows
private theorem box5091_14_gram1_run0_eq : (box5091_14_gram0_left.bind (run row5091Orientation.signs 8 0x6032321021303210426132612130321032612130321032612130326121303210)) = box5091_14_gram1_run0 := by decide +kernel

private def box5091_14_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram1_run0.bind (run row5091Orientation.signs 8 0x60323210213032104261326121303210))).map Grid.toRows)
private def box5091_14_gram1_run8 : Option (Grid 12) := box5091_14_gram1_run8Rows.map Grid.ofRows
private theorem box5091_14_gram1_run8_eq : (box5091_14_gram1_run0.bind (run row5091Orientation.signs 8 0x60323210213032104261326121303210)) = box5091_14_gram1_run8 := by decide +kernel

private theorem box5091_14_gram1_run : box5091_14_gram0_left.bind (run row5091Orientation.signs 16 0x6032321021303210426132612130321032612130321032612130326121303210) = box5091_14_gram1_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x6032321021303210426132612130321032612130321032612130326121303210 box5091_14_gram1_run0_eq (box5091_14_gram1_run8_eq)

private def box5091_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram1_run8 0 0 5 6 (104845622248726) false).map Grid.toRows)
private def box5091_14_gram1_left : Option (Grid 12) := box5091_14_gram1_leftRows.map Grid.ofRows
private theorem box5091_14_gram1_left_eq : splitChild? row5091Orientation.signs box5091_14_gram1_run8 0 0 5 6 (104845622248726) false = box5091_14_gram1_left := by decide +kernel

private def box5091_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram1_run8 0 0 5 6 (104845622248726) true).map Grid.toRows)
private def box5091_14_gram1_right : Option (Grid 12) := box5091_14_gram1_rightRows.map Grid.ofRows
private theorem box5091_14_gram1_right_eq : splitChild? row5091Orientation.signs box5091_14_gram1_run8 0 0 5 6 (104845622248726) true = box5091_14_gram1_right := by decide +kernel

private theorem box5091_14_gram2_run : box5091_14_gram1_left.bind (run row5091Orientation.signs 0 0x0) = box5091_14_gram1_left :=
  run_from_zero row5091Orientation.signs 0 box5091_14_gram1_left

private def box5091_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram1_left 0 0 6 7 (73299565726940) false).map Grid.toRows)
private def box5091_14_gram2_left : Option (Grid 12) := box5091_14_gram2_leftRows.map Grid.ofRows
private theorem box5091_14_gram2_left_eq : splitChild? row5091Orientation.signs box5091_14_gram1_left 0 0 6 7 (73299565726940) false = box5091_14_gram2_left := by decide +kernel

private def box5091_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram1_left 0 0 6 7 (73299565726940) true).map Grid.toRows)
private def box5091_14_gram2_right : Option (Grid 12) := box5091_14_gram2_rightRows.map Grid.ofRows
private theorem box5091_14_gram2_right_eq : splitChild? row5091Orientation.signs box5091_14_gram1_left 0 0 6 7 (73299565726940) true = box5091_14_gram2_right := by decide +kernel

private def box5091_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram2_left.bind (run row5091Orientation.signs 6 0x3120327676b33260b3766072))).map Grid.toRows)
private def box5091_14_gram3_run0 : Option (Grid 12) := box5091_14_gram3_run0Rows.map Grid.ofRows
private theorem box5091_14_gram3_run0_eq : (box5091_14_gram2_left.bind (run row5091Orientation.signs 6 0x3120327676b33260b3766072)) = box5091_14_gram3_run0 := by decide +kernel

private theorem box5091_14_gram3_run : box5091_14_gram2_left.bind (run row5091Orientation.signs 6 0x3120327676b33260b3766072) = box5091_14_gram3_run0 :=
  box5091_14_gram3_run0_eq

def box5091_14_gram3 : Tree 12 := .close 6 0x3120327676b33260b3766072
private theorem box5091_14_gram3_checked : box5091_14_gram3.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box5091_14_gram3_run (by decide +kernel)

private def box5091_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram2_right.bind (run row5091Orientation.signs 1 0xb376))).map Grid.toRows)
private def box5091_14_gram4_run0 : Option (Grid 12) := box5091_14_gram4_run0Rows.map Grid.ofRows
private theorem box5091_14_gram4_run0_eq : (box5091_14_gram2_right.bind (run row5091Orientation.signs 1 0xb376)) = box5091_14_gram4_run0 := by decide +kernel

private theorem box5091_14_gram4_run : box5091_14_gram2_right.bind (run row5091Orientation.signs 1 0xb376) = box5091_14_gram4_run0 :=
  box5091_14_gram4_run0_eq

private def box5091_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram4_run0 0 0 5 6 (66811992253718) false).map Grid.toRows)
private def box5091_14_gram4_left : Option (Grid 12) := box5091_14_gram4_leftRows.map Grid.ofRows
private theorem box5091_14_gram4_left_eq : splitChild? row5091Orientation.signs box5091_14_gram4_run0 0 0 5 6 (66811992253718) false = box5091_14_gram4_left := by decide +kernel

private def box5091_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram4_run0 0 0 5 6 (66811992253718) true).map Grid.toRows)
private def box5091_14_gram4_right : Option (Grid 12) := box5091_14_gram4_rightRows.map Grid.ofRows
private theorem box5091_14_gram4_right_eq : splitChild? row5091Orientation.signs box5091_14_gram4_run0 0 0 5 6 (66811992253718) true = box5091_14_gram4_right := by decide +kernel

private theorem box5091_14_gram5_run : box5091_14_gram4_left.bind (run row5091Orientation.signs 0 0x0) = box5091_14_gram4_left :=
  run_from_zero row5091Orientation.signs 0 box5091_14_gram4_left

private def box5091_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram4_left 0 0 6 7 (93590589175073) false).map Grid.toRows)
private def box5091_14_gram5_left : Option (Grid 12) := box5091_14_gram5_leftRows.map Grid.ofRows
private theorem box5091_14_gram5_left_eq : splitChild? row5091Orientation.signs box5091_14_gram4_left 0 0 6 7 (93590589175073) false = box5091_14_gram5_left := by decide +kernel

private def box5091_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram4_left 0 0 6 7 (93590589175073) true).map Grid.toRows)
private def box5091_14_gram5_right : Option (Grid 12) := box5091_14_gram5_rightRows.map Grid.ofRows
private theorem box5091_14_gram5_right_eq : splitChild? row5091Orientation.signs box5091_14_gram4_left 0 0 6 7 (93590589175073) true = box5091_14_gram5_right := by decide +kernel

private def box5091_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram5_left.bind (run row5091Orientation.signs 8 0x106361727132603221303210327672632130321032b7b27672632130321032b7b27672632130321032b7b276726321303210213032b7b376))).map Grid.toRows)
private def box5091_14_gram6_run0 : Option (Grid 12) := box5091_14_gram6_run0Rows.map Grid.ofRows
private theorem box5091_14_gram6_run0_eq : (box5091_14_gram5_left.bind (run row5091Orientation.signs 8 0x106361727132603221303210327672632130321032b7b27672632130321032b7b27672632130321032b7b276726321303210213032b7b376)) = box5091_14_gram6_run0 := by decide +kernel

private def box5091_14_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram6_run0.bind (run row5091Orientation.signs 8 0x106361727132603221303210327672632130321032b7b27672632130321032b7b276726321303210))).map Grid.toRows)
private def box5091_14_gram6_run8 : Option (Grid 12) := box5091_14_gram6_run8Rows.map Grid.ofRows
private theorem box5091_14_gram6_run8_eq : (box5091_14_gram6_run0.bind (run row5091Orientation.signs 8 0x106361727132603221303210327672632130321032b7b27672632130321032b7b276726321303210)) = box5091_14_gram6_run8 := by decide +kernel

private def box5091_14_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram6_run8.bind (run row5091Orientation.signs 8 0x106361727132603221303210327672632130321032b7b276))).map Grid.toRows)
private def box5091_14_gram6_run16 : Option (Grid 12) := box5091_14_gram6_run16Rows.map Grid.ofRows
private theorem box5091_14_gram6_run16_eq : (box5091_14_gram6_run8.bind (run row5091Orientation.signs 8 0x106361727132603221303210327672632130321032b7b276)) = box5091_14_gram6_run16 := by decide +kernel

private def box5091_14_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram6_run16.bind (run row5091Orientation.signs 4 0x1063617271326032))).map Grid.toRows)
private def box5091_14_gram6_run24 : Option (Grid 12) := box5091_14_gram6_run24Rows.map Grid.ofRows
private theorem box5091_14_gram6_run24_eq : (box5091_14_gram6_run16.bind (run row5091Orientation.signs 4 0x1063617271326032)) = box5091_14_gram6_run24 := by decide +kernel

private theorem box5091_14_gram6_run : box5091_14_gram5_left.bind (run row5091Orientation.signs 28 0x106361727132603221303210327672632130321032b7b27672632130321032b7b27672632130321032b7b276726321303210213032b7b376) = box5091_14_gram6_run24 :=
  run_from_eq row5091Orientation.signs 8 20 0x106361727132603221303210327672632130321032b7b27672632130321032b7b27672632130321032b7b276726321303210213032b7b376 box5091_14_gram6_run0_eq (run_from_eq row5091Orientation.signs 8 12 0x106361727132603221303210327672632130321032b7b27672632130321032b7b276726321303210 box5091_14_gram6_run8_eq (run_from_eq row5091Orientation.signs 8 4 0x106361727132603221303210327672632130321032b7b276 box5091_14_gram6_run16_eq (box5091_14_gram6_run24_eq)))

def box5091_14_gram6 : Tree 12 := .close 28 0x106361727132603221303210327672632130321032b7b27672632130321032b7b27672632130321032b7b276726321303210213032b7b376
private theorem box5091_14_gram6_checked : box5091_14_gram6.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box5091_14_gram6_run (by decide +kernel)

private def box5091_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram5_right.bind (run row5091Orientation.signs 8 0x6032321021303210b83221303210213032b7b3768276))).map Grid.toRows)
private def box5091_14_gram7_run0 : Option (Grid 12) := box5091_14_gram7_run0Rows.map Grid.ofRows
private theorem box5091_14_gram7_run0_eq : (box5091_14_gram5_right.bind (run row5091Orientation.signs 8 0x6032321021303210b83221303210213032b7b3768276)) = box5091_14_gram7_run0 := by decide +kernel

private def box5091_14_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram7_run0.bind (run row5091Orientation.signs 3 0x603232102130))).map Grid.toRows)
private def box5091_14_gram7_run8 : Option (Grid 12) := box5091_14_gram7_run8Rows.map Grid.ofRows
private theorem box5091_14_gram7_run8_eq : (box5091_14_gram7_run0.bind (run row5091Orientation.signs 3 0x603232102130)) = box5091_14_gram7_run8 := by decide +kernel

private theorem box5091_14_gram7_run : box5091_14_gram5_right.bind (run row5091Orientation.signs 11 0x6032321021303210b83221303210213032b7b3768276) = box5091_14_gram7_run8 :=
  run_from_eq row5091Orientation.signs 8 3 0x6032321021303210b83221303210213032b7b3768276 box5091_14_gram7_run0_eq (box5091_14_gram7_run8_eq)

private def box5091_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram7_run8 0 0 5 6 (47795177256214) false).map Grid.toRows)
private def box5091_14_gram7_left : Option (Grid 12) := box5091_14_gram7_leftRows.map Grid.ofRows
private theorem box5091_14_gram7_left_eq : splitChild? row5091Orientation.signs box5091_14_gram7_run8 0 0 5 6 (47795177256214) false = box5091_14_gram7_left := by decide +kernel

private def box5091_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram7_run8 0 0 5 6 (47795177256214) true).map Grid.toRows)
private def box5091_14_gram7_right : Option (Grid 12) := box5091_14_gram7_rightRows.map Grid.ofRows
private theorem box5091_14_gram7_right_eq : splitChild? row5091Orientation.signs box5091_14_gram7_run8 0 0 5 6 (47795177256214) true = box5091_14_gram7_right := by decide +kernel

private def box5091_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram7_left.bind (run row5091Orientation.signs 6 0x506353b7b5769365a265b563))).map Grid.toRows)
private def box5091_14_gram8_run0 : Option (Grid 12) := box5091_14_gram8_run0Rows.map Grid.ofRows
private theorem box5091_14_gram8_run0_eq : (box5091_14_gram7_left.bind (run row5091Orientation.signs 6 0x506353b7b5769365a265b563)) = box5091_14_gram8_run0 := by decide +kernel

private theorem box5091_14_gram8_run : box5091_14_gram7_left.bind (run row5091Orientation.signs 6 0x506353b7b5769365a265b563) = box5091_14_gram8_run0 :=
  box5091_14_gram8_run0_eq

private def box5091_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram8_run0 0 0 6 7 (103736100899140) false).map Grid.toRows)
private def box5091_14_gram8_left : Option (Grid 12) := box5091_14_gram8_leftRows.map Grid.ofRows
private theorem box5091_14_gram8_left_eq : splitChild? row5091Orientation.signs box5091_14_gram8_run0 0 0 6 7 (103736100899140) false = box5091_14_gram8_left := by decide +kernel

private def box5091_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram8_run0 0 0 6 7 (103736100899140) true).map Grid.toRows)
private def box5091_14_gram8_right : Option (Grid 12) := box5091_14_gram8_rightRows.map Grid.ofRows
private theorem box5091_14_gram8_right_eq : splitChild? row5091Orientation.signs box5091_14_gram8_run0 0 0 6 7 (103736100899140) true = box5091_14_gram8_right := by decide +kernel

private def box5091_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram8_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376))).map Grid.toRows)
private def box5091_14_gram9_run0 : Option (Grid 12) := box5091_14_gram9_run0Rows.map Grid.ofRows
private theorem box5091_14_gram9_run0_eq : (box5091_14_gram8_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376)) = box5091_14_gram9_run0 := by decide +kernel

private theorem box5091_14_gram9_run : box5091_14_gram8_left.bind (run row5091Orientation.signs 5 0x31203276726332b7b376) = box5091_14_gram9_run0 :=
  box5091_14_gram9_run0_eq

def box5091_14_gram9 : Tree 12 := .close 5 0x31203276726332b7b376
private theorem box5091_14_gram9_checked : box5091_14_gram9.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram8_left = true :=
  Tree.checkToFrom_close_eq box5091_14_gram9_run (by decide +kernel)

private def box5091_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram8_right.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b685a6b876b5768576b376b2768276a675))).map Grid.toRows)
private def box5091_14_gram10_run0 : Option (Grid 12) := box5091_14_gram10_run0Rows.map Grid.ofRows
private theorem box5091_14_gram10_run0_eq : (box5091_14_gram8_right.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b685a6b876b5768576b376b2768276a675)) = box5091_14_gram10_run0 := by decide +kernel

private def box5091_14_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run0.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b6))).map Grid.toRows)
private def box5091_14_gram10_run8 : Option (Grid 12) := box5091_14_gram10_run8Rows.map Grid.ofRows
private theorem box5091_14_gram10_run8_eq : (box5091_14_gram10_run0.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b6)) = box5091_14_gram10_run8 := by decide +kernel

private def box5091_14_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run8.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352))).map Grid.toRows)
private def box5091_14_gram10_run16 : Option (Grid 12) := box5091_14_gram10_run16Rows.map Grid.ofRows
private theorem box5091_14_gram10_run16_eq : (box5091_14_gram10_run8.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352)) = box5091_14_gram10_run16 := by decide +kernel

private def box5091_14_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run16.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b7))).map Grid.toRows)
private def box5091_14_gram10_run24 : Option (Grid 12) := box5091_14_gram10_run24Rows.map Grid.ofRows
private theorem box5091_14_gram10_run24_eq : (box5091_14_gram10_run16.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b7)) = box5091_14_gram10_run24 := by decide +kernel

private def box5091_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run24.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b563))).map Grid.toRows)
private def box5091_14_gram10_run32 : Option (Grid 12) := box5091_14_gram10_run32Rows.map Grid.ofRows
private theorem box5091_14_gram10_run32_eq : (box5091_14_gram10_run24.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b563)) = box5091_14_gram10_run32 := by decide +kernel

private def box5091_14_gram10_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run32.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b1325132))).map Grid.toRows)
private def box5091_14_gram10_run40 : Option (Grid 12) := box5091_14_gram10_run40Rows.map Grid.ofRows
private theorem box5091_14_gram10_run40_eq : (box5091_14_gram10_run32.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9918498536153816261528532b1325132)) = box5091_14_gram10_run40 := by decide +kernel

private def box5091_14_gram10_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run40.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9))).map Grid.toRows)
private def box5091_14_gram10_run48 : Option (Grid 12) := box5091_14_gram10_run48Rows.map Grid.ofRows
private theorem box5091_14_gram10_run48_eq : (box5091_14_gram10_run40.bind (run row5091Orientation.signs 8 0x10535362506251326032503265212130321051b9)) = box5091_14_gram10_run48 := by decide +kernel

private def box5091_14_gram10_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram10_run48.bind (run row5091Orientation.signs 2 0x10535362))).map Grid.toRows)
private def box5091_14_gram10_run56 : Option (Grid 12) := box5091_14_gram10_run56Rows.map Grid.ofRows
private theorem box5091_14_gram10_run56_eq : (box5091_14_gram10_run48.bind (run row5091Orientation.signs 2 0x10535362)) = box5091_14_gram10_run56 := by decide +kernel

private theorem box5091_14_gram10_run : box5091_14_gram8_right.bind (run row5091Orientation.signs 58 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b685a6b876b5768576b376b2768276a675) = box5091_14_gram10_run56 :=
  run_from_eq row5091Orientation.signs 8 50 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b685a6b876b5768576b376b2768276a675 box5091_14_gram10_run0_eq (run_from_eq row5091Orientation.signs 8 42 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b6 box5091_14_gram10_run8_eq (run_from_eq row5091Orientation.signs 8 34 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352 box5091_14_gram10_run16_eq (run_from_eq row5091Orientation.signs 8 26 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b7 box5091_14_gram10_run24_eq (run_from_eq row5091Orientation.signs 8 18 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b563 box5091_14_gram10_run32_eq (run_from_eq row5091Orientation.signs 8 10 0x10535362506251326032503265212130321051b9918498536153816261528532b1325132 box5091_14_gram10_run40_eq (run_from_eq row5091Orientation.signs 8 2 0x10535362506251326032503265212130321051b9 box5091_14_gram10_run48_eq (box5091_14_gram10_run56_eq)))))))

def box5091_14_gram10 : Tree 12 := .close 58 0x10535362506251326032503265212130321051b9918498536153816261528532b13251322130321093ba53b783b6b2863276b56382536153b832853251322130321053b732b783b6b276827672a5b563a253a352b8322130512093b753b732b7a38787b685a6b876b5768576b376b2768276a675
private theorem box5091_14_gram10_checked : box5091_14_gram10.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram10_run (by decide +kernel)

def box5091_14_gram8 : Tree 12 := .split 6 0x506353b7b5769365a265b563 6 7 (103736100899140) box5091_14_gram9 box5091_14_gram10
private theorem box5091_14_gram8_checked : box5091_14_gram8.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram8_run box5091_14_gram8_left_eq box5091_14_gram8_right_eq box5091_14_gram9_checked box5091_14_gram10_checked

private def box5091_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram7_right.bind (run row5091Orientation.signs 8 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b650636032213032b772a5a2655376a675))).map Grid.toRows)
private def box5091_14_gram11_run0 : Option (Grid 12) := box5091_14_gram11_run0Rows.map Grid.ofRows
private theorem box5091_14_gram11_run0_eq : (box5091_14_gram7_right.bind (run row5091Orientation.signs 8 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b650636032213032b772a5a2655376a675)) = box5091_14_gram11_run0 := by decide +kernel

private def box5091_14_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram11_run0.bind (run row5091Orientation.signs 8 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b6))).map Grid.toRows)
private def box5091_14_gram11_run8 : Option (Grid 12) := box5091_14_gram11_run8Rows.map Grid.ofRows
private theorem box5091_14_gram11_run8_eq : (box5091_14_gram11_run0.bind (run row5091Orientation.signs 8 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b6)) = box5091_14_gram11_run8 := by decide +kernel

private def box5091_14_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram11_run8.bind (run row5091Orientation.signs 8 0xba32a3703210327632a5a375a075a065a073706350636053))).map Grid.toRows)
private def box5091_14_gram11_run16 : Option (Grid 12) := box5091_14_gram11_run16Rows.map Grid.ofRows
private theorem box5091_14_gram11_run16_eq : (box5091_14_gram11_run8.bind (run row5091Orientation.signs 8 0xba32a3703210327632a5a375a075a065a073706350636053)) = box5091_14_gram11_run16 := by decide +kernel

private def box5091_14_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram11_run16.bind (run row5091Orientation.signs 4 0xba32a37032103276))).map Grid.toRows)
private def box5091_14_gram11_run24 : Option (Grid 12) := box5091_14_gram11_run24Rows.map Grid.ofRows
private theorem box5091_14_gram11_run24_eq : (box5091_14_gram11_run16.bind (run row5091Orientation.signs 4 0xba32a37032103276)) = box5091_14_gram11_run24 := by decide +kernel

private theorem box5091_14_gram11_run : box5091_14_gram7_right.bind (run row5091Orientation.signs 28 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b650636032213032b772a5a2655376a675) = box5091_14_gram11_run24 :=
  run_from_eq row5091Orientation.signs 8 20 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b650636032213032b772a5a2655376a675 box5091_14_gram11_run0_eq (run_from_eq row5091Orientation.signs 8 12 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b6 box5091_14_gram11_run8_eq (run_from_eq row5091Orientation.signs 8 4 0xba32a3703210327632a5a375a075a065a073706350636053 box5091_14_gram11_run16_eq (box5091_14_gram11_run24_eq)))

def box5091_14_gram11 : Tree 12 := .close 28 0xba32a3703210327632a5a375a075a065a073706350636053a3b25362a062506221303210a38787b650636032213032b772a5a2655376a675
private theorem box5091_14_gram11_checked : box5091_14_gram11.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram11_run (by decide +kernel)

def box5091_14_gram7 : Tree 12 := .split 11 0x6032321021303210b83221303210213032b7b3768276 5 6 (47795177256214) box5091_14_gram8 box5091_14_gram11
private theorem box5091_14_gram7_checked : box5091_14_gram7.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box5091_14_gram7_run box5091_14_gram7_left_eq box5091_14_gram7_right_eq box5091_14_gram8_checked box5091_14_gram11_checked

def box5091_14_gram5 : Tree 12 := .split 0 0x0 6 7 (93590589175073) box5091_14_gram6 box5091_14_gram7
private theorem box5091_14_gram5_checked : box5091_14_gram5.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram5_run box5091_14_gram5_left_eq box5091_14_gram5_right_eq box5091_14_gram6_checked box5091_14_gram7_checked

private def box5091_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram4_right.bind (run row5091Orientation.signs 4 0x425193b797655162))).map Grid.toRows)
private def box5091_14_gram12_run0 : Option (Grid 12) := box5091_14_gram12_run0Rows.map Grid.ofRows
private theorem box5091_14_gram12_run0_eq : (box5091_14_gram4_right.bind (run row5091Orientation.signs 4 0x425193b797655162)) = box5091_14_gram12_run0 := by decide +kernel

private theorem box5091_14_gram12_run : box5091_14_gram4_right.bind (run row5091Orientation.signs 4 0x425193b797655162) = box5091_14_gram12_run0 :=
  box5091_14_gram12_run0_eq

private def box5091_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram12_run0 0 0 6 7 (93590589175073) false).map Grid.toRows)
private def box5091_14_gram12_left : Option (Grid 12) := box5091_14_gram12_leftRows.map Grid.ofRows
private theorem box5091_14_gram12_left_eq : splitChild? row5091Orientation.signs box5091_14_gram12_run0 0 0 6 7 (93590589175073) false = box5091_14_gram12_left := by decide +kernel

private def box5091_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram12_run0 0 0 6 7 (93590589175073) true).map Grid.toRows)
private def box5091_14_gram12_right : Option (Grid 12) := box5091_14_gram12_rightRows.map Grid.ofRows
private theorem box5091_14_gram12_right_eq : splitChild? row5091Orientation.signs box5091_14_gram12_run0 0 0 6 7 (93590589175073) true = box5091_14_gram12_right := by decide +kernel

private def box5091_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram12_left.bind (run row5091Orientation.signs 8 0x9375976593656573765353414321213042103210516240314321213032b7b376))).map Grid.toRows)
private def box5091_14_gram13_run0 : Option (Grid 12) := box5091_14_gram13_run0Rows.map Grid.ofRows
private theorem box5091_14_gram13_run0_eq : (box5091_14_gram12_left.bind (run row5091Orientation.signs 8 0x9375976593656573765353414321213042103210516240314321213032b7b376)) = box5091_14_gram13_run0 := by decide +kernel

private def box5091_14_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram13_run0.bind (run row5091Orientation.signs 8 0x93759765936565737653534143212130))).map Grid.toRows)
private def box5091_14_gram13_run8 : Option (Grid 12) := box5091_14_gram13_run8Rows.map Grid.ofRows
private theorem box5091_14_gram13_run8_eq : (box5091_14_gram13_run0.bind (run row5091Orientation.signs 8 0x93759765936565737653534143212130)) = box5091_14_gram13_run8 := by decide +kernel

private theorem box5091_14_gram13_run : box5091_14_gram12_left.bind (run row5091Orientation.signs 16 0x9375976593656573765353414321213042103210516240314321213032b7b376) = box5091_14_gram13_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x9375976593656573765353414321213042103210516240314321213032b7b376 box5091_14_gram13_run0_eq (box5091_14_gram13_run8_eq)

def box5091_14_gram13 : Tree 12 := .close 16 0x9375976593656573765353414321213042103210516240314321213032b7b376
private theorem box5091_14_gram13_checked : box5091_14_gram13.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box5091_14_gram13_run (by decide +kernel)

private def box5091_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram12_right.bind (run row5091Orientation.signs 8 0xb3a5a375b57353414321213042103210a387516240314321213032b7b576b376))).map Grid.toRows)
private def box5091_14_gram14_run0 : Option (Grid 12) := box5091_14_gram14_run0Rows.map Grid.ofRows
private theorem box5091_14_gram14_run0_eq : (box5091_14_gram12_right.bind (run row5091Orientation.signs 8 0xb3a5a375b57353414321213042103210a387516240314321213032b7b576b376)) = box5091_14_gram14_run0 := by decide +kernel

private def box5091_14_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram14_run0.bind (run row5091Orientation.signs 8 0xb3a5a375b57353414321213042103210))).map Grid.toRows)
private def box5091_14_gram14_run8 : Option (Grid 12) := box5091_14_gram14_run8Rows.map Grid.ofRows
private theorem box5091_14_gram14_run8_eq : (box5091_14_gram14_run0.bind (run row5091Orientation.signs 8 0xb3a5a375b57353414321213042103210)) = box5091_14_gram14_run8 := by decide +kernel

private theorem box5091_14_gram14_run : box5091_14_gram12_right.bind (run row5091Orientation.signs 16 0xb3a5a375b57353414321213042103210a387516240314321213032b7b576b376) = box5091_14_gram14_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0xb3a5a375b57353414321213042103210a387516240314321213032b7b576b376 box5091_14_gram14_run0_eq (box5091_14_gram14_run8_eq)

def box5091_14_gram14 : Tree 12 := .close 16 0xb3a5a375b57353414321213042103210a387516240314321213032b7b576b376
private theorem box5091_14_gram14_checked : box5091_14_gram14.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram14_run (by decide +kernel)

def box5091_14_gram12 : Tree 12 := .split 4 0x425193b797655162 6 7 (93590589175073) box5091_14_gram13 box5091_14_gram14
private theorem box5091_14_gram12_checked : box5091_14_gram12.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram4_right = true :=
  Tree.checkToFrom_split_eq box5091_14_gram12_run box5091_14_gram12_left_eq box5091_14_gram12_right_eq box5091_14_gram13_checked box5091_14_gram14_checked

def box5091_14_gram4 : Tree 12 := .split 1 0xb376 5 6 (66811992253718) box5091_14_gram5 box5091_14_gram12
private theorem box5091_14_gram4_checked : box5091_14_gram4.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box5091_14_gram4_run box5091_14_gram4_left_eq box5091_14_gram4_right_eq box5091_14_gram5_checked box5091_14_gram12_checked

def box5091_14_gram2 : Tree 12 := .split 0 0x0 6 7 (73299565726940) box5091_14_gram3 box5091_14_gram4
private theorem box5091_14_gram2_checked : box5091_14_gram2.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram2_run box5091_14_gram2_left_eq box5091_14_gram2_right_eq box5091_14_gram3_checked box5091_14_gram4_checked

private def box5091_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062))).map Grid.toRows)
private def box5091_14_gram15_run0 : Option (Grid 12) := box5091_14_gram15_run0Rows.map Grid.ofRows
private theorem box5091_14_gram15_run0_eq : (box5091_14_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062)) = box5091_14_gram15_run0 := by decide +kernel

private theorem box5091_14_gram15_run : box5091_14_gram1_right.bind (run row5091Orientation.signs 6 0x504140314350541051625062) = box5091_14_gram15_run0 :=
  box5091_14_gram15_run0_eq

def box5091_14_gram15 : Tree 12 := .close 6 0x504140314350541051625062
private theorem box5091_14_gram15_checked : box5091_14_gram15.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram15_run (by decide +kernel)

def box5091_14_gram1 : Tree 12 := .split 16 0x6032321021303210426132612130321032612130321032612130326121303210 5 6 (104845622248726) box5091_14_gram2 box5091_14_gram15
private theorem box5091_14_gram1_checked : box5091_14_gram1.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram1_run box5091_14_gram1_left_eq box5091_14_gram1_right_eq box5091_14_gram2_checked box5091_14_gram15_checked

private def box5091_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram0_right.bind (run row5091Orientation.signs 8 0x321070632130321060323261213032103261213032103261213032103261213085a7857676a5425365728762326121303210))).map Grid.toRows)
private def box5091_14_gram16_run0 : Option (Grid 12) := box5091_14_gram16_run0Rows.map Grid.ofRows
private theorem box5091_14_gram16_run0_eq : (box5091_14_gram0_right.bind (run row5091Orientation.signs 8 0x321070632130321060323261213032103261213032103261213032103261213085a7857676a5425365728762326121303210)) = box5091_14_gram16_run0 := by decide +kernel

private def box5091_14_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram16_run0.bind (run row5091Orientation.signs 8 0x321070632130321060323261213032103261213032103261213032103261213085a7))).map Grid.toRows)
private def box5091_14_gram16_run8 : Option (Grid 12) := box5091_14_gram16_run8Rows.map Grid.ofRows
private theorem box5091_14_gram16_run8_eq : (box5091_14_gram16_run0.bind (run row5091Orientation.signs 8 0x321070632130321060323261213032103261213032103261213032103261213085a7)) = box5091_14_gram16_run8 := by decide +kernel

private def box5091_14_gram16_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram16_run8.bind (run row5091Orientation.signs 8 0x321070632130321060323261213032103261))).map Grid.toRows)
private def box5091_14_gram16_run16 : Option (Grid 12) := box5091_14_gram16_run16Rows.map Grid.ofRows
private theorem box5091_14_gram16_run16_eq : (box5091_14_gram16_run8.bind (run row5091Orientation.signs 8 0x321070632130321060323261213032103261)) = box5091_14_gram16_run16 := by decide +kernel

private def box5091_14_gram16_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram16_run16.bind (run row5091Orientation.signs 1 0x3210))).map Grid.toRows)
private def box5091_14_gram16_run24 : Option (Grid 12) := box5091_14_gram16_run24Rows.map Grid.ofRows
private theorem box5091_14_gram16_run24_eq : (box5091_14_gram16_run16.bind (run row5091Orientation.signs 1 0x3210)) = box5091_14_gram16_run24 := by decide +kernel

private theorem box5091_14_gram16_run : box5091_14_gram0_right.bind (run row5091Orientation.signs 25 0x321070632130321060323261213032103261213032103261213032103261213085a7857676a5425365728762326121303210) = box5091_14_gram16_run24 :=
  run_from_eq row5091Orientation.signs 8 17 0x321070632130321060323261213032103261213032103261213032103261213085a7857676a5425365728762326121303210 box5091_14_gram16_run0_eq (run_from_eq row5091Orientation.signs 8 9 0x321070632130321060323261213032103261213032103261213032103261213085a7 box5091_14_gram16_run8_eq (run_from_eq row5091Orientation.signs 8 1 0x321070632130321060323261213032103261 box5091_14_gram16_run16_eq (box5091_14_gram16_run24_eq)))

private def box5091_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram16_run24 0 0 5 6 (80581988373270) false).map Grid.toRows)
private def box5091_14_gram16_left : Option (Grid 12) := box5091_14_gram16_leftRows.map Grid.ofRows
private theorem box5091_14_gram16_left_eq : splitChild? row5091Orientation.signs box5091_14_gram16_run24 0 0 5 6 (80581988373270) false = box5091_14_gram16_left := by decide +kernel

private def box5091_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram16_run24 0 0 5 6 (80581988373270) true).map Grid.toRows)
private def box5091_14_gram16_right : Option (Grid 12) := box5091_14_gram16_rightRows.map Grid.ofRows
private theorem box5091_14_gram16_right_eq : splitChild? row5091Orientation.signs box5091_14_gram16_run24 0 0 5 6 (80581988373270) true = box5091_14_gram16_right := by decide +kernel

private def box5091_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram16_left.bind (run row5091Orientation.signs 1 0xa675))).map Grid.toRows)
private def box5091_14_gram17_run0 : Option (Grid 12) := box5091_14_gram17_run0Rows.map Grid.ofRows
private theorem box5091_14_gram17_run0_eq : (box5091_14_gram16_left.bind (run row5091Orientation.signs 1 0xa675)) = box5091_14_gram17_run0 := by decide +kernel

private theorem box5091_14_gram17_run : box5091_14_gram16_left.bind (run row5091Orientation.signs 1 0xa675) = box5091_14_gram17_run0 :=
  box5091_14_gram17_run0_eq

private def box5091_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram17_run0 0 0 5 6 (54680175315990) false).map Grid.toRows)
private def box5091_14_gram17_left : Option (Grid 12) := box5091_14_gram17_leftRows.map Grid.ofRows
private theorem box5091_14_gram17_left_eq : splitChild? row5091Orientation.signs box5091_14_gram17_run0 0 0 5 6 (54680175315990) false = box5091_14_gram17_left := by decide +kernel

private def box5091_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram17_run0 0 0 5 6 (54680175315990) true).map Grid.toRows)
private def box5091_14_gram17_right : Option (Grid 12) := box5091_14_gram17_rightRows.map Grid.ofRows
private theorem box5091_14_gram17_right_eq : splitChild? row5091Orientation.signs box5091_14_gram17_run0 0 0 5 6 (54680175315990) true = box5091_14_gram17_right := by decide +kernel

private def box5091_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram17_left.bind (run row5091Orientation.signs 6 0xb832b376827676a5a6759365))).map Grid.toRows)
private def box5091_14_gram18_run0 : Option (Grid 12) := box5091_14_gram18_run0Rows.map Grid.ofRows
private theorem box5091_14_gram18_run0_eq : (box5091_14_gram17_left.bind (run row5091Orientation.signs 6 0xb832b376827676a5a6759365)) = box5091_14_gram18_run0 := by decide +kernel

private theorem box5091_14_gram18_run : box5091_14_gram17_left.bind (run row5091Orientation.signs 6 0xb832b376827676a5a6759365) = box5091_14_gram18_run0 :=
  box5091_14_gram18_run0_eq

private def box5091_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram18_run0 0 0 6 7 (134239266883612) false).map Grid.toRows)
private def box5091_14_gram18_left : Option (Grid 12) := box5091_14_gram18_leftRows.map Grid.ofRows
private theorem box5091_14_gram18_left_eq : splitChild? row5091Orientation.signs box5091_14_gram18_run0 0 0 6 7 (134239266883612) false = box5091_14_gram18_left := by decide +kernel

private def box5091_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram18_run0 0 0 6 7 (134239266883612) true).map Grid.toRows)
private def box5091_14_gram18_right : Option (Grid 12) := box5091_14_gram18_rightRows.map Grid.ofRows
private theorem box5091_14_gram18_right_eq : splitChild? row5091Orientation.signs box5091_14_gram18_run0 0 0 6 7 (134239266883612) true = box5091_14_gram18_right := by decide +kernel

private def box5091_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram18_left.bind (run row5091Orientation.signs 8 0xb5a385a7a38787b6b832b286b832b286b832b286b173b832b876b3768276))).map Grid.toRows)
private def box5091_14_gram19_run0 : Option (Grid 12) := box5091_14_gram19_run0Rows.map Grid.ofRows
private theorem box5091_14_gram19_run0_eq : (box5091_14_gram18_left.bind (run row5091Orientation.signs 8 0xb5a385a7a38787b6b832b286b832b286b832b286b173b832b876b3768276)) = box5091_14_gram19_run0 := by decide +kernel

private def box5091_14_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram19_run0.bind (run row5091Orientation.signs 7 0xb5a385a7a38787b6b832b286b832))).map Grid.toRows)
private def box5091_14_gram19_run8 : Option (Grid 12) := box5091_14_gram19_run8Rows.map Grid.ofRows
private theorem box5091_14_gram19_run8_eq : (box5091_14_gram19_run0.bind (run row5091Orientation.signs 7 0xb5a385a7a38787b6b832b286b832)) = box5091_14_gram19_run8 := by decide +kernel

private theorem box5091_14_gram19_run : box5091_14_gram18_left.bind (run row5091Orientation.signs 15 0xb5a385a7a38787b6b832b286b832b286b832b286b173b832b876b3768276) = box5091_14_gram19_run8 :=
  run_from_eq row5091Orientation.signs 8 7 0xb5a385a7a38787b6b832b286b832b286b832b286b173b832b876b3768276 box5091_14_gram19_run0_eq (box5091_14_gram19_run8_eq)

private def box5091_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram19_run8 0 0 5 6 (41729268787350) false).map Grid.toRows)
private def box5091_14_gram19_left : Option (Grid 12) := box5091_14_gram19_leftRows.map Grid.ofRows
private theorem box5091_14_gram19_left_eq : splitChild? row5091Orientation.signs box5091_14_gram19_run8 0 0 5 6 (41729268787350) false = box5091_14_gram19_left := by decide +kernel

private def box5091_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram19_run8 0 0 5 6 (41729268787350) true).map Grid.toRows)
private def box5091_14_gram19_right : Option (Grid 12) := box5091_14_gram19_rightRows.map Grid.ofRows
private theorem box5091_14_gram19_right_eq : splitChild? row5091Orientation.signs box5091_14_gram19_run8 0 0 5 6 (41729268787350) true = box5091_14_gram19_right := by decide +kernel

private def box5091_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram19_left.bind (run row5091Orientation.signs 8 0x5063b832321072a5a253213032102130a265326553b7b576a6757465a3659365))).map Grid.toRows)
private def box5091_14_gram20_run0 : Option (Grid 12) := box5091_14_gram20_run0Rows.map Grid.ofRows
private theorem box5091_14_gram20_run0_eq : (box5091_14_gram19_left.bind (run row5091Orientation.signs 8 0x5063b832321072a5a253213032102130a265326553b7b576a6757465a3659365)) = box5091_14_gram20_run0 := by decide +kernel

private def box5091_14_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram20_run0.bind (run row5091Orientation.signs 8 0x5063b832321072a5a253213032102130))).map Grid.toRows)
private def box5091_14_gram20_run8 : Option (Grid 12) := box5091_14_gram20_run8Rows.map Grid.ofRows
private theorem box5091_14_gram20_run8_eq : (box5091_14_gram20_run0.bind (run row5091Orientation.signs 8 0x5063b832321072a5a253213032102130)) = box5091_14_gram20_run8 := by decide +kernel

private theorem box5091_14_gram20_run : box5091_14_gram19_left.bind (run row5091Orientation.signs 16 0x5063b832321072a5a253213032102130a265326553b7b576a6757465a3659365) = box5091_14_gram20_run8 :=
  run_from_eq row5091Orientation.signs 8 8 0x5063b832321072a5a253213032102130a265326553b7b576a6757465a3659365 box5091_14_gram20_run0_eq (box5091_14_gram20_run8_eq)

private def box5091_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram20_run8 0 0 6 7 (124060439753409) false).map Grid.toRows)
private def box5091_14_gram20_left : Option (Grid 12) := box5091_14_gram20_leftRows.map Grid.ofRows
private theorem box5091_14_gram20_left_eq : splitChild? row5091Orientation.signs box5091_14_gram20_run8 0 0 6 7 (124060439753409) false = box5091_14_gram20_left := by decide +kernel

private def box5091_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5091Orientation.signs box5091_14_gram20_run8 0 0 6 7 (124060439753409) true).map Grid.toRows)
private def box5091_14_gram20_right : Option (Grid 12) := box5091_14_gram20_rightRows.map Grid.ofRows
private theorem box5091_14_gram20_right_eq : splitChild? row5091Orientation.signs box5091_14_gram20_run8 0 0 6 7 (124060439753409) true = box5091_14_gram20_right := by decide +kernel

private def box5091_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram20_left.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b732b783b6b286b876b576b37682765120))).map Grid.toRows)
private def box5091_14_gram21_run0 : Option (Grid 12) := box5091_14_gram21_run0Rows.map Grid.ofRows
private theorem box5091_14_gram21_run0_eq : (box5091_14_gram20_left.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b732b783b6b286b876b576b37682765120)) = box5091_14_gram21_run0 := by decide +kernel

private def box5091_14_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run0.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b7))).map Grid.toRows)
private def box5091_14_gram21_run8 : Option (Grid 12) := box5091_14_gram21_run8Rows.map Grid.ofRows
private theorem box5091_14_gram21_run8_eq : (box5091_14_gram21_run0.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b7)) = box5091_14_gram21_run8 := by decide +kernel

private def box5091_14_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run8.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b563))).map Grid.toRows)
private def box5091_14_gram21_run16 : Option (Grid 12) := box5091_14_gram21_run16Rows.map Grid.ofRows
private theorem box5091_14_gram21_run16_eq : (box5091_14_gram21_run8.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b563)) = box5091_14_gram21_run16 := by decide +kernel

private def box5091_14_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run16.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b74287))).map Grid.toRows)
private def box5091_14_gram21_run24 : Option (Grid 12) := box5091_14_gram21_run24Rows.map Grid.ofRows
private theorem box5091_14_gram21_run24_eq : (box5091_14_gram21_run16.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b74287)) = box5091_14_gram21_run24 := by decide +kernel

private def box5091_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run24.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b421))).map Grid.toRows)
private def box5091_14_gram21_run32 : Option (Grid 12) := box5091_14_gram21_run32Rows.map Grid.ofRows
private theorem box5091_14_gram21_run32_eq : (box5091_14_gram21_run24.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b421)) = box5091_14_gram21_run32 := by decide +kernel

private def box5091_14_gram21_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run32.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853))).map Grid.toRows)
private def box5091_14_gram21_run40 : Option (Grid 12) := box5091_14_gram21_run40Rows.map Grid.ofRows
private theorem box5091_14_gram21_run40_eq : (box5091_14_gram21_run32.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853)) = box5091_14_gram21_run40 := by decide +kernel

private def box5091_14_gram21_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run40.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b63276))).map Grid.toRows)
private def box5091_14_gram21_run48 : Option (Grid 12) := box5091_14_gram21_run48Rows.map Grid.ofRows
private theorem box5091_14_gram21_run48_eq : (box5091_14_gram21_run40.bind (run row5091Orientation.signs 8 0x98539843853293514351321093ba54b951b953b7a38783b63276)) = box5091_14_gram21_run48 := by decide +kernel

private def box5091_14_gram21_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram21_run48.bind (run row5091Orientation.signs 5 0x98539843853293514351))).map Grid.toRows)
private def box5091_14_gram21_run56 : Option (Grid 12) := box5091_14_gram21_run56Rows.map Grid.ofRows
private theorem box5091_14_gram21_run56_eq : (box5091_14_gram21_run48.bind (run row5091Orientation.signs 5 0x98539843853293514351)) = box5091_14_gram21_run56 := by decide +kernel

private theorem box5091_14_gram21_run : box5091_14_gram20_left.bind (run row5091Orientation.signs 61 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b732b783b6b286b876b576b37682765120) = box5091_14_gram21_run56 :=
  run_from_eq row5091Orientation.signs 8 53 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b732b783b6b286b876b576b37682765120 box5091_14_gram21_run0_eq (run_from_eq row5091Orientation.signs 8 45 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b7 box5091_14_gram21_run8_eq (run_from_eq row5091Orientation.signs 8 37 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b563 box5091_14_gram21_run16_eq (run_from_eq row5091Orientation.signs 8 29 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b74287 box5091_14_gram21_run24_eq (run_from_eq row5091Orientation.signs 8 21 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b421 box5091_14_gram21_run32_eq (run_from_eq row5091Orientation.signs 8 13 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853 box5091_14_gram21_run40_eq (run_from_eq row5091Orientation.signs 8 5 0x98539843853293514351321093ba54b951b953b7a38783b63276 box5091_14_gram21_run48_eq (box5091_14_gram21_run56_eq)))))))

def box5091_14_gram21 : Tree 12 := .close 61 0x98539843853293514351321093ba54b951b953b7a38783b6327672a5ba75a975876591659184b5639853a25381626152b8328532b1325132b42142702130321096b793b753b732b7428783b6b28697b597658765a3657483b56382536153b8328532b1325132213053b732b783b6b286b876b576b37682765120
private theorem box5091_14_gram21_checked : box5091_14_gram21.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box5091_14_gram21_run (by decide +kernel)

private def box5091_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram20_right.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6b286b876b5768576b3768276a6757465))).map Grid.toRows)
private def box5091_14_gram22_run0 : Option (Grid 12) := box5091_14_gram22_run0Rows.map Grid.ofRows
private theorem box5091_14_gram22_run0_eq : (box5091_14_gram20_right.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6b286b876b5768576b3768276a6757465)) = box5091_14_gram22_run0 := by decide +kernel

private def box5091_14_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run0.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6))).map Grid.toRows)
private def box5091_14_gram22_run8 : Option (Grid 12) := box5091_14_gram22_run8Rows.map Grid.ofRows
private theorem box5091_14_gram22_run8_eq : (box5091_14_gram22_run0.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6)) = box5091_14_gram22_run8 := by decide +kernel

private def box5091_14_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run8.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253))).map Grid.toRows)
private def box5091_14_gram22_run16 : Option (Grid 12) := box5091_14_gram22_run16Rows.map Grid.ofRows
private theorem box5091_14_gram22_run16_eq : (box5091_14_gram22_run8.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253)) = box5091_14_gram22_run16 := by decide +kernel

private def box5091_14_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run16.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6))).map Grid.toRows)
private def box5091_14_gram22_run24 : Option (Grid 12) := box5091_14_gram22_run24Rows.map Grid.ofRows
private theorem box5091_14_gram22_run24_eq : (box5091_14_gram22_run16.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6)) = box5091_14_gram22_run24 := by decide +kernel

private def box5091_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run24.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421))).map Grid.toRows)
private def box5091_14_gram22_run32 : Option (Grid 12) := box5091_14_gram22_run32Rows.map Grid.ofRows
private theorem box5091_14_gram22_run32_eq : (box5091_14_gram22_run24.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421)) = box5091_14_gram22_run32 := by decide +kernel

private def box5091_14_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run32.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5))).map Grid.toRows)
private def box5091_14_gram22_run40 : Option (Grid 12) := box5091_14_gram22_run40Rows.map Grid.ofRows
private theorem box5091_14_gram22_run40_eq : (box5091_14_gram22_run32.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5)) = box5091_14_gram22_run40 := by decide +kernel

private def box5091_14_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run40.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130))).map Grid.toRows)
private def box5091_14_gram22_run48 : Option (Grid 12) := box5091_14_gram22_run48Rows.map Grid.ofRows
private theorem box5091_14_gram22_run48_eq : (box5091_14_gram22_run40.bind (run row5091Orientation.signs 8 0x8154548381438372817287328532713251324321427051402130)) = box5091_14_gram22_run48 := by decide +kernel

private def box5091_14_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram22_run48.bind (run row5091Orientation.signs 5 0x81545483814383728172))).map Grid.toRows)
private def box5091_14_gram22_run56 : Option (Grid 12) := box5091_14_gram22_run56Rows.map Grid.ofRows
private theorem box5091_14_gram22_run56_eq : (box5091_14_gram22_run48.bind (run row5091Orientation.signs 5 0x81545483814383728172)) = box5091_14_gram22_run56 := by decide +kernel

private theorem box5091_14_gram22_run : box5091_14_gram20_right.bind (run row5091Orientation.signs 61 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6b286b876b5768576b3768276a6757465) = box5091_14_gram22_run56 :=
  run_from_eq row5091Orientation.signs 8 53 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6b286b876b5768576b3768276a6757465 box5091_14_gram22_run0_eq (run_from_eq row5091Orientation.signs 8 45 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6 box5091_14_gram22_run8_eq (run_from_eq row5091Orientation.signs 8 37 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253 box5091_14_gram22_run16_eq (run_from_eq row5091Orientation.signs 8 29 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6 box5091_14_gram22_run24_eq (run_from_eq row5091Orientation.signs 8 21 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421 box5091_14_gram22_run32_eq (run_from_eq row5091Orientation.signs 8 13 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5 box5091_14_gram22_run40_eq (run_from_eq row5091Orientation.signs 8 5 0x8154548381438372817287328532713251324321427051402130 box5091_14_gram22_run48_eq (box5091_14_gram22_run56_eq)))))))

def box5091_14_gram22 : Tree 12 := .close 61 0x8154548381438372817287328532713251324321427051402130321054b942873287408783b6827672a5a25380625062b832873250324031b421432142702130321032b7a387428783b6b286827687a572a5a26574837063a253b8328532b1326032213053b783b632b6b286b876b5768576b3768276a6757465
private theorem box5091_14_gram22_checked : box5091_14_gram22.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram22_run (by decide +kernel)

def box5091_14_gram20 : Tree 12 := .split 16 0x5063b832321072a5a253213032102130a265326553b7b576a6757465a3659365 6 7 (124060439753409) box5091_14_gram21 box5091_14_gram22
private theorem box5091_14_gram20_checked : box5091_14_gram20.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram20_run box5091_14_gram20_left_eq box5091_14_gram20_right_eq box5091_14_gram21_checked box5091_14_gram22_checked

private def box5091_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram19_right.bind (run row5091Orientation.signs 8 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387b576857632a5a6758765a265b5a35362))).map Grid.toRows)
private def box5091_14_gram23_run0 : Option (Grid 12) := box5091_14_gram23_run0Rows.map Grid.ofRows
private theorem box5091_14_gram23_run0_eq : (box5091_14_gram19_right.bind (run row5091Orientation.signs 8 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387b576857632a5a6758765a265b5a35362)) = box5091_14_gram23_run0 := by decide +kernel

private def box5091_14_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram23_run0.bind (run row5091Orientation.signs 8 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387))).map Grid.toRows)
private def box5091_14_gram23_run8 : Option (Grid 12) := box5091_14_gram23_run8Rows.map Grid.ofRows
private theorem box5091_14_gram23_run8_eq : (box5091_14_gram23_run0.bind (run row5091Orientation.signs 8 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387)) = box5091_14_gram23_run8 := by decide +kernel

private def box5091_14_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram23_run8.bind (run row5091Orientation.signs 8 0xa5735362321053a7a38787a532a5a365))).map Grid.toRows)
private def box5091_14_gram23_run16 : Option (Grid 12) := box5091_14_gram23_run16Rows.map Grid.ofRows
private theorem box5091_14_gram23_run16_eq : (box5091_14_gram23_run8.bind (run row5091Orientation.signs 8 0xa5735362321053a7a38787a532a5a365)) = box5091_14_gram23_run16 := by decide +kernel

private theorem box5091_14_gram23_run : box5091_14_gram19_right.bind (run row5091Orientation.signs 24 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387b576857632a5a6758765a265b5a35362) = box5091_14_gram23_run16 :=
  run_from_eq row5091Orientation.signs 8 16 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387b576857632a5a6758765a265b5a35362 box5091_14_gram23_run0_eq (run_from_eq row5091Orientation.signs 8 8 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387 box5091_14_gram23_run8_eq (box5091_14_gram23_run16_eq))

def box5091_14_gram23 : Tree 12 := .close 24 0xa5735362321053a7a38787a532a5a365a265a2b3a3b25362213053b785a7a387b576857632a5a6758765a265b5a35362
private theorem box5091_14_gram23_checked : box5091_14_gram23.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram23_run (by decide +kernel)

def box5091_14_gram19 : Tree 12 := .split 15 0xb5a385a7a38787b6b832b286b832b286b832b286b173b832b876b3768276 5 6 (41729268787350) box5091_14_gram20 box5091_14_gram23
private theorem box5091_14_gram19_checked : box5091_14_gram19.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram19_run box5091_14_gram19_left_eq box5091_14_gram19_right_eq box5091_14_gram20_checked box5091_14_gram23_checked

private def box5091_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram18_right.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576b376a2768276a6759765746570638762))).map Grid.toRows)
private def box5091_14_gram24_run0 : Option (Grid 12) := box5091_14_gram24_run0Rows.map Grid.ofRows
private theorem box5091_14_gram24_run0_eq : (box5091_14_gram18_right.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576b376a2768276a6759765746570638762)) = box5091_14_gram24_run0 := by decide +kernel

private def box5091_14_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run0.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576))).map Grid.toRows)
private def box5091_14_gram24_run8 : Option (Grid 12) := box5091_14_gram24_run8Rows.map Grid.ofRows
private theorem box5091_14_gram24_run8_eq : (box5091_14_gram24_run0.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576)) = box5091_14_gram24_run8 := by decide +kernel

private def box5091_14_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run8.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832))).map Grid.toRows)
private def box5091_14_gram24_run16 : Option (Grid 12) := box5091_14_gram24_run16Rows.map Grid.ofRows
private theorem box5091_14_gram24_run16_eq : (box5091_14_gram24_run8.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832)) = box5091_14_gram24_run16 := by decide +kernel

private def box5091_14_gram24_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run16.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b6))).map Grid.toRows)
private def box5091_14_gram24_run24 : Option (Grid 12) := box5091_14_gram24_run24Rows.map Grid.ofRows
private theorem box5091_14_gram24_run24_eq : (box5091_14_gram24_run16.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b6)) = box5091_14_gram24_run24 := by decide +kernel

private def box5091_14_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run24.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130))).map Grid.toRows)
private def box5091_14_gram24_run32 : Option (Grid 12) := box5091_14_gram24_run32Rows.map Grid.ofRows
private theorem box5091_14_gram24_run32_eq : (box5091_14_gram24_run24.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130)) = box5091_14_gram24_run32 := by decide +kernel

private def box5091_14_gram24_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run32.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b39783))).map Grid.toRows)
private def box5091_14_gram24_run40 : Option (Grid 12) := box5091_14_gram24_run40Rows.map Grid.ofRows
private theorem box5091_14_gram24_run40_eq : (box5091_14_gram24_run32.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b39783)) = box5091_14_gram24_run40 := by decide +kernel

private def box5091_14_gram24_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run40.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a38742873287))).map Grid.toRows)
private def box5091_14_gram24_run48 : Option (Grid 12) := box5091_14_gram24_run48Rows.map Grid.ofRows
private theorem box5091_14_gram24_run48_eq : (box5091_14_gram24_run40.bind (run row5091Orientation.signs 8 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a38742873287)) = box5091_14_gram24_run48 := by decide +kernel

private def box5091_14_gram24_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run48.bind (run row5091Orientation.signs 8 0x40877495978554935483708398438043837280728732853240314321))).map Grid.toRows)
private def box5091_14_gram24_run56 : Option (Grid 12) := box5091_14_gram24_run56Rows.map Grid.ofRows
private theorem box5091_14_gram24_run56_eq : (box5091_14_gram24_run48.bind (run row5091Orientation.signs 8 0x40877495978554935483708398438043837280728732853240314321)) = box5091_14_gram24_run56 := by decide +kernel

private def box5091_14_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram24_run56.bind (run row5091Orientation.signs 6 0x408774959785549354837083))).map Grid.toRows)
private def box5091_14_gram24_run64 : Option (Grid 12) := box5091_14_gram24_run64Rows.map Grid.ofRows
private theorem box5091_14_gram24_run64_eq : (box5091_14_gram24_run56.bind (run row5091Orientation.signs 6 0x408774959785549354837083)) = box5091_14_gram24_run64 := by decide +kernel

private theorem box5091_14_gram24_run : box5091_14_gram18_right.bind (run row5091Orientation.signs 70 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576b376a2768276a6759765746570638762) = box5091_14_gram24_run64 :=
  run_from_eq row5091Orientation.signs 8 62 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576b376a2768276a6759765746570638762 box5091_14_gram24_run0_eq (run_from_eq row5091Orientation.signs 8 54 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576 box5091_14_gram24_run8_eq (run_from_eq row5091Orientation.signs 8 46 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832 box5091_14_gram24_run16_eq (run_from_eq row5091Orientation.signs 8 38 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b6 box5091_14_gram24_run24_eq (run_from_eq row5091Orientation.signs 8 30 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130 box5091_14_gram24_run32_eq (run_from_eq row5091Orientation.signs 8 22 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b39783 box5091_14_gram24_run40_eq (run_from_eq row5091Orientation.signs 8 14 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a38742873287 box5091_14_gram24_run48_eq (run_from_eq row5091Orientation.signs 8 6 0x40877495978554935483708398438043837280728732853240314321 box5091_14_gram24_run56_eq (box5091_14_gram24_run64_eq))))))))

def box5091_14_gram24 : Tree 12 := .close 70 0x4087749597855493548370839843804383728072873285324031432142702130321093ba53a7a3874287328783b687a572a5a9757465a365a2b3978374837063b83260324031432142702130321093ba85a753a76487a387428783b632b6b28687a572a57465a365a265b832213093b785a7648732b6b286b8768576b376a2768276a6759765746570638762
private theorem box5091_14_gram24_checked : box5091_14_gram24.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram24_run (by decide +kernel)

def box5091_14_gram18 : Tree 12 := .split 6 0xb832b376827676a5a6759365 6 7 (134239266883612) box5091_14_gram19 box5091_14_gram24
private theorem box5091_14_gram18_checked : box5091_14_gram18.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram18_run box5091_14_gram18_left_eq box5091_14_gram18_right_eq box5091_14_gram19_checked box5091_14_gram24_checked

private def box5091_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram17_right.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265))).map Grid.toRows)
private def box5091_14_gram25_run0 : Option (Grid 12) := box5091_14_gram25_run0Rows.map Grid.ofRows
private theorem box5091_14_gram25_run0_eq : (box5091_14_gram17_right.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265)) = box5091_14_gram25_run0 := by decide +kernel

private def box5091_14_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram25_run0.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a062))).map Grid.toRows)
private def box5091_14_gram25_run8 : Option (Grid 12) := box5091_14_gram25_run8Rows.map Grid.ofRows
private theorem box5091_14_gram25_run8_eq : (box5091_14_gram25_run0.bind (run row5091Orientation.signs 8 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a062)) = box5091_14_gram25_run8 := by decide +kernel

private def box5091_14_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram25_run8.bind (run row5091Orientation.signs 6 0x70a5a075a073706350626052))).map Grid.toRows)
private def box5091_14_gram25_run16 : Option (Grid 12) := box5091_14_gram25_run16Rows.map Grid.ofRows
private theorem box5091_14_gram25_run16_eq : (box5091_14_gram25_run8.bind (run row5091Orientation.signs 6 0x70a5a075a073706350626052)) = box5091_14_gram25_run16 := by decide +kernel

private theorem box5091_14_gram25_run : box5091_14_gram17_right.bind (run row5091Orientation.signs 22 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265) = box5091_14_gram25_run16 :=
  run_from_eq row5091Orientation.signs 8 14 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265 box5091_14_gram25_run0_eq (run_from_eq row5091Orientation.signs 8 6 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a062 box5091_14_gram25_run8_eq (box5091_14_gram25_run16_eq))

def box5091_14_gram25 : Tree 12 := .close 22 0x70a5a075a073706350626052603232ba50a7a38787a5a265a073a06285a7a3878576b37676a5a6758765a265
private theorem box5091_14_gram25_checked : box5091_14_gram25.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram25_run (by decide +kernel)

def box5091_14_gram17 : Tree 12 := .split 1 0xa675 5 6 (54680175315990) box5091_14_gram18 box5091_14_gram25
private theorem box5091_14_gram17_checked : box5091_14_gram17.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box5091_14_gram17_run box5091_14_gram17_left_eq box5091_14_gram17_right_eq box5091_14_gram18_checked box5091_14_gram25_checked

private def box5091_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5091_14_gram16_right.bind (run row5091Orientation.signs 3 0x85a785768765))).map Grid.toRows)
private def box5091_14_gram26_run0 : Option (Grid 12) := box5091_14_gram26_run0Rows.map Grid.ofRows
private theorem box5091_14_gram26_run0_eq : (box5091_14_gram16_right.bind (run row5091Orientation.signs 3 0x85a785768765)) = box5091_14_gram26_run0 := by decide +kernel

private theorem box5091_14_gram26_run : box5091_14_gram16_right.bind (run row5091Orientation.signs 3 0x85a785768765) = box5091_14_gram26_run0 :=
  box5091_14_gram26_run0_eq

def box5091_14_gram26 : Tree 12 := .close 3 0x85a785768765
private theorem box5091_14_gram26_checked : box5091_14_gram26.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box5091_14_gram26_run (by decide +kernel)

def box5091_14_gram16 : Tree 12 := .split 25 0x321070632130321060323261213032103261213032103261213032103261213085a7857676a5425365728762326121303210 5 6 (80581988373270) box5091_14_gram17 box5091_14_gram26
private theorem box5091_14_gram16_checked : box5091_14_gram16.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box5091_14_gram16_run box5091_14_gram16_left_eq box5091_14_gram16_right_eq box5091_14_gram17_checked box5091_14_gram26_checked

def box5091_14_gram0 : Tree 12 := .split 7 0x4031213074835163657243815120 6 7 (113881612623207) box5091_14_gram1 box5091_14_gram16
private theorem box5091_14_gram0_checked : box5091_14_gram0.checkToFrom row5091Orientation.signs (fun _ => false) box5091_14_start = true :=
  Tree.checkToFrom_split_eq box5091_14_gram0_run box5091_14_gram0_left_eq box5091_14_gram0_right_eq box5091_14_gram1_checked box5091_14_gram16_checked

def box5091_14 : CoherenceTree 12 := .box box5091_14_gram0

theorem box5091_14_checked : box5091_14.withAngles row5091Pattern row5091Orientation.signs row5091Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5091Pattern) (s := row5091Orientation.signs) (cuts := row5091Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box5091_14_gram0)
    box5091_14_start_eq box5091_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
