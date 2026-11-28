module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part42.Row14299Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14299 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14299_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14299Pattern row14299Cuts (203787883138514, 204526754952379)))).map Grid.toRows)
private def box14299_0_start : Option (Grid 12) := box14299_0_startRows.map Grid.ofRows
private theorem box14299_0_start_eq : (some (angleStart row14299Pattern row14299Cuts (203787883138514, 204526754952379))) = box14299_0_start := by decide +kernel

private def box14299_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_start.bind (run row14299Orientation.signs 23 0x4031213043103210a871a83021303210b097508243a1b041a731a031403121303210b1978295a194a09321303210))).map Grid.toRows)
private def box14299_0_gram0_run0 : Option (Grid 12) := box14299_0_gram0_run0Rows.map Grid.ofRows
private theorem box14299_0_gram0_run0_eq : (box14299_0_start.bind (run row14299Orientation.signs 23 0x4031213043103210a871a83021303210b097508243a1b041a731a031403121303210b1978295a194a09321303210)) = box14299_0_gram0_run0 := by decide +kernel

private theorem box14299_0_gram0_run : box14299_0_start.bind (run row14299Orientation.signs 23 0x4031213043103210a871a83021303210b097508243a1b041a731a031403121303210b1978295a194a09321303210) = box14299_0_gram0_run0 :=
  box14299_0_gram0_run0_eq

private def box14299_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_0_gram0_run0 0 0 3 11 (-89366360539612) false).map Grid.toRows)
private def box14299_0_gram0_left : Option (Grid 12) := box14299_0_gram0_leftRows.map Grid.ofRows
private theorem box14299_0_gram0_left_eq : splitChild? row14299Orientation.signs box14299_0_gram0_run0 0 0 3 11 (-89366360539612) false = box14299_0_gram0_left := by decide +kernel

private def box14299_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_0_gram0_run0 0 0 3 11 (-89366360539612) true).map Grid.toRows)
private def box14299_0_gram0_right : Option (Grid 12) := box14299_0_gram0_rightRows.map Grid.ofRows
private theorem box14299_0_gram0_right_eq : splitChild? row14299Orientation.signs box14299_0_gram0_run0 0 0 3 11 (-89366360539612) true = box14299_0_gram0_right := by decide +kernel

private def box14299_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram0_left.bind (run row14299Orientation.signs 32 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0a590b94070b9b09772a6a895a0945084a781a281408184b0a5908250b94070b9a895a09450845082408184b0a59082505084408184b0408184b0b09340314310))).map Grid.toRows)
private def box14299_0_gram1_run0 : Option (Grid 12) := box14299_0_gram1_run0Rows.map Grid.ofRows
private theorem box14299_0_gram1_run0_eq : (box14299_0_gram0_left.bind (run row14299Orientation.signs 32 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0a590b94070b9b09772a6a895a0945084a781a281408184b0a5908250b94070b9a895a09450845082408184b0a59082505084408184b0408184b0b09340314310)) = box14299_0_gram1_run0 := by decide +kernel

private def box14299_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram1_run0.bind (run row14299Orientation.signs 32 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0))).map Grid.toRows)
private def box14299_0_gram1_run32 : Option (Grid 12) := box14299_0_gram1_run32Rows.map Grid.ofRows
private theorem box14299_0_gram1_run32_eq : (box14299_0_gram1_run0.bind (run row14299Orientation.signs 32 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0)) = box14299_0_gram1_run32 := by decide +kernel

private def box14299_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram1_run32.bind (run row14299Orientation.signs 32 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6))).map Grid.toRows)
private def box14299_0_gram1_run64 : Option (Grid 12) := box14299_0_gram1_run64Rows.map Grid.ofRows
private theorem box14299_0_gram1_run64_eq : (box14299_0_gram1_run32.bind (run row14299Orientation.signs 32 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6)) = box14299_0_gram1_run64 := by decide +kernel

private def box14299_0_gram1_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram1_run64.bind (run row14299Orientation.signs 25 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a2718271))).map Grid.toRows)
private def box14299_0_gram1_run96 : Option (Grid 12) := box14299_0_gram1_run96Rows.map Grid.ofRows
private theorem box14299_0_gram1_run96_eq : (box14299_0_gram1_run64.bind (run row14299Orientation.signs 25 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a2718271)) = box14299_0_gram1_run96 := by decide +kernel

private theorem box14299_0_gram1_run : box14299_0_gram0_left.bind (run row14299Orientation.signs 121 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0a590b94070b9b09772a6a895a0945084a781a281408184b0a5908250b94070b9a895a09450845082408184b0a59082505084408184b0408184b0b09340314310) = box14299_0_gram1_run96 :=
  run_from_eq row14299Orientation.signs 32 89 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0a590b94070b9b09772a6a895a0945084a781a281408184b0a5908250b94070b9a895a09450845082408184b0a59082505084408184b0408184b0b09340314310 box14299_0_gram1_run0_eq (run_from_eq row14299Orientation.signs 32 57 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0 box14299_0_gram1_run32_eq (run_from_eq row14299Orientation.signs 32 25 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6 box14299_0_gram1_run64_eq (box14299_0_gram1_run96_eq)))

private def box14299_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_0_gram1_run96 0 0 3 4 (84872771984652) false).map Grid.toRows)
private def box14299_0_gram1_left : Option (Grid 12) := box14299_0_gram1_leftRows.map Grid.ofRows
private theorem box14299_0_gram1_left_eq : splitChild? row14299Orientation.signs box14299_0_gram1_run96 0 0 3 4 (84872771984652) false = box14299_0_gram1_left := by decide +kernel

private def box14299_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_0_gram1_run96 0 0 3 4 (84872771984652) true).map Grid.toRows)
private def box14299_0_gram1_right : Option (Grid 12) := box14299_0_gram1_rightRows.map Grid.ofRows
private theorem box14299_0_gram1_right_eq : splitChild? row14299Orientation.signs box14299_0_gram1_run96 0 0 3 4 (84872771984652) true = box14299_0_gram1_right := by decide +kernel

private def box14299_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram1_left.bind (run row14299Orientation.signs 17 0xa052a2312130321021a8a895a194a0945084a843a5439143a2718271403184b08250))).map Grid.toRows)
private def box14299_0_gram2_run0 : Option (Grid 12) := box14299_0_gram2_run0Rows.map Grid.ofRows
private theorem box14299_0_gram2_run0_eq : (box14299_0_gram1_left.bind (run row14299Orientation.signs 17 0xa052a2312130321021a8a895a194a0945084a843a5439143a2718271403184b08250)) = box14299_0_gram2_run0 := by decide +kernel

private theorem box14299_0_gram2_run : box14299_0_gram1_left.bind (run row14299Orientation.signs 17 0xa052a2312130321021a8a895a194a0945084a843a5439143a2718271403184b08250) = box14299_0_gram2_run0 :=
  box14299_0_gram2_run0_eq

def box14299_0_gram2 : Tree 12 := .close 17 0xa052a2312130321021a8a895a194a0945084a843a5439143a2718271403184b08250
private theorem box14299_0_gram2_checked : box14299_0_gram2.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box14299_0_gram2_run (by decide +kernel)

private def box14299_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram1_right.bind (run row14299Orientation.signs 7 0x805282a0a0945084a06240314310))).map Grid.toRows)
private def box14299_0_gram3_run0 : Option (Grid 12) := box14299_0_gram3_run0Rows.map Grid.ofRows
private theorem box14299_0_gram3_run0_eq : (box14299_0_gram1_right.bind (run row14299Orientation.signs 7 0x805282a0a0945084a06240314310)) = box14299_0_gram3_run0 := by decide +kernel

private theorem box14299_0_gram3_run : box14299_0_gram1_right.bind (run row14299Orientation.signs 7 0x805282a0a0945084a06240314310) = box14299_0_gram3_run0 :=
  box14299_0_gram3_run0_eq

def box14299_0_gram3 : Tree 12 := .close 7 0x805282a0a0945084a06240314310
private theorem box14299_0_gram3_checked : box14299_0_gram3.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box14299_0_gram3_run (by decide +kernel)

def box14299_0_gram1 : Tree 12 := .split 121 0x53b953b8b09772a6508450826072a7814081a271827184b08250b940b54070b9b09772a6a89550845082a7814081a271827184b0a5908250b940b09772a6a89550845082a7814081a27184b0a5908250b940b09772a6a895a09450845082a7814081a27184b0a5908250b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a0945084a7814081a27184b0a590b94070b9b09772a6a895a09450845082a7814081a27184b0a590b94070b9b09772a6a895a0945084a781a281408184b0a5908250b94070b9a895a09450845082408184b0a59082505084408184b0408184b0b09340314310 3 4 (84872771984652) box14299_0_gram2 box14299_0_gram3
private theorem box14299_0_gram1_checked : box14299_0_gram1.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box14299_0_gram1_run box14299_0_gram1_left_eq box14299_0_gram1_right_eq box14299_0_gram2_checked box14299_0_gram3_checked

private def box14299_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram0_right.bind (run row14299Orientation.signs 4 0x431087b340314310))).map Grid.toRows)
private def box14299_0_gram4_run0 : Option (Grid 12) := box14299_0_gram4_run0Rows.map Grid.ofRows
private theorem box14299_0_gram4_run0_eq : (box14299_0_gram0_right.bind (run row14299Orientation.signs 4 0x431087b340314310)) = box14299_0_gram4_run0 := by decide +kernel

private theorem box14299_0_gram4_run : box14299_0_gram0_right.bind (run row14299Orientation.signs 4 0x431087b340314310) = box14299_0_gram4_run0 :=
  box14299_0_gram4_run0_eq

private def box14299_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_0_gram4_run0 0 0 3 4 (89172183444750) false).map Grid.toRows)
private def box14299_0_gram4_left : Option (Grid 12) := box14299_0_gram4_leftRows.map Grid.ofRows
private theorem box14299_0_gram4_left_eq : splitChild? row14299Orientation.signs box14299_0_gram4_run0 0 0 3 4 (89172183444750) false = box14299_0_gram4_left := by decide +kernel

private def box14299_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14299Orientation.signs box14299_0_gram4_run0 0 0 3 4 (89172183444750) true).map Grid.toRows)
private def box14299_0_gram4_right : Option (Grid 12) := box14299_0_gram4_rightRows.map Grid.ofRows
private theorem box14299_0_gram4_right_eq : splitChild? row14299Orientation.signs box14299_0_gram4_run0 0 0 3 4 (89172183444750) true = box14299_0_gram4_right := by decide +kernel

private def box14299_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram4_left.bind (run row14299Orientation.signs 32 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a2719840534072a6a8955084a543a271403184909840534072a6508443a1a781a271a731403172a6a895a194a543914343a1a781a23184909840a8955394a194a54391434031))).map Grid.toRows)
private def box14299_0_gram5_run0 : Option (Grid 12) := box14299_0_gram5_run0Rows.map Grid.ofRows
private theorem box14299_0_gram5_run0_eq : (box14299_0_gram4_left.bind (run row14299Orientation.signs 32 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a2719840534072a6a8955084a543a271403184909840534072a6508443a1a781a271a731403172a6a895a194a543914343a1a781a23184909840a8955394a194a54391434031)) = box14299_0_gram5_run0 := by decide +kernel

private def box14299_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram5_run0.bind (run row14299Orientation.signs 22 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a27198405340))).map Grid.toRows)
private def box14299_0_gram5_run32 : Option (Grid 12) := box14299_0_gram5_run32Rows.map Grid.ofRows
private theorem box14299_0_gram5_run32_eq : (box14299_0_gram5_run0.bind (run row14299Orientation.signs 22 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a27198405340)) = box14299_0_gram5_run32 := by decide +kernel

private theorem box14299_0_gram5_run : box14299_0_gram4_left.bind (run row14299Orientation.signs 54 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a2719840534072a6a8955084a543a271403184909840534072a6508443a1a781a271a731403172a6a895a194a543914343a1a781a23184909840a8955394a194a54391434031) = box14299_0_gram5_run32 :=
  run_from_eq row14299Orientation.signs 32 22 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a2719840534072a6a8955084a543a271403184909840534072a6508443a1a781a271a731403172a6a895a194a543914343a1a781a23184909840a8955394a194a54391434031 box14299_0_gram5_run0_eq (box14299_0_gram5_run32_eq)

def box14299_0_gram5 : Tree 12 := .close 54 0x40a990a4a062a23121303210219772a692856072a271827172a6a781a27172a6a895a543a781a2719840534072a6a8955084a543a271403184909840534072a6508443a1a781a271a731403172a6a895a194a543914343a1a781a23184909840a8955394a194a54391434031
private theorem box14299_0_gram5_checked : box14299_0_gram5.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box14299_0_gram5_run (by decide +kernel)

private def box14299_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14299_0_gram4_right.bind (run row14299Orientation.signs 14 0x805282a1a871a84121808250a1945084914380434031843043104031))).map Grid.toRows)
private def box14299_0_gram6_run0 : Option (Grid 12) := box14299_0_gram6_run0Rows.map Grid.ofRows
private theorem box14299_0_gram6_run0_eq : (box14299_0_gram4_right.bind (run row14299Orientation.signs 14 0x805282a1a871a84121808250a1945084914380434031843043104031)) = box14299_0_gram6_run0 := by decide +kernel

private theorem box14299_0_gram6_run : box14299_0_gram4_right.bind (run row14299Orientation.signs 14 0x805282a1a871a84121808250a1945084914380434031843043104031) = box14299_0_gram6_run0 :=
  box14299_0_gram6_run0_eq

def box14299_0_gram6 : Tree 12 := .close 14 0x805282a1a871a84121808250a1945084914380434031843043104031
private theorem box14299_0_gram6_checked : box14299_0_gram6.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box14299_0_gram6_run (by decide +kernel)

def box14299_0_gram4 : Tree 12 := .split 4 0x431087b340314310 3 4 (89172183444750) box14299_0_gram5 box14299_0_gram6
private theorem box14299_0_gram4_checked : box14299_0_gram4.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box14299_0_gram4_run box14299_0_gram4_left_eq box14299_0_gram4_right_eq box14299_0_gram5_checked box14299_0_gram6_checked

def box14299_0_gram0 : Tree 12 := .split 23 0x4031213043103210a871a83021303210b097508243a1b041a731a031403121303210b1978295a194a09321303210 3 11 (-89366360539612) box14299_0_gram1 box14299_0_gram4
private theorem box14299_0_gram0_checked : box14299_0_gram0.checkToFrom row14299Orientation.signs (fun _ => false) box14299_0_start = true :=
  Tree.checkToFrom_split_eq box14299_0_gram0_run box14299_0_gram0_left_eq box14299_0_gram0_right_eq box14299_0_gram1_checked box14299_0_gram4_checked

def box14299_0 : CoherenceTree 12 := .box box14299_0_gram0

theorem box14299_0_checked : box14299_0.withAngles row14299Pattern row14299Orientation.signs row14299Cuts
    (fun _ _ => false) (203787883138514, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14299Pattern) (s := row14299Orientation.signs) (cuts := row14299Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204526754952379)) (t := box14299_0_gram0)
    box14299_0_start_eq box14299_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
