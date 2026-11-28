module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_15_gram207_run : box12133_15_gram179_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram179_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram179_right

private def box12133_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram179_right 0 0 1 8 (187705735890370) false).map Grid.toRows)
private def box12133_15_gram207_left : Option (Grid 12) := box12133_15_gram207_leftRows.map Grid.ofRows
private theorem box12133_15_gram207_left_eq : splitChild? row12133Orientation.signs box12133_15_gram179_right 0 0 1 8 (187705735890370) false = box12133_15_gram207_left := by decide +kernel

private def box12133_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram179_right 0 0 1 8 (187705735890370) true).map Grid.toRows)
private def box12133_15_gram207_right : Option (Grid 12) := box12133_15_gram207_rightRows.map Grid.ofRows
private theorem box12133_15_gram207_right_eq : splitChild? row12133Orientation.signs box12133_15_gram179_right 0 0 1 8 (187705735890370) true = box12133_15_gram207_right := by decide +kernel

private def box12133_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram207_left.bind (run row12133Orientation.signs 3 0x403143818031))).map Grid.toRows)
private def box12133_15_gram208_run0 : Option (Grid 12) := box12133_15_gram208_run0Rows.map Grid.ofRows
private theorem box12133_15_gram208_run0_eq : (box12133_15_gram207_left.bind (run row12133Orientation.signs 3 0x403143818031)) = box12133_15_gram208_run0 := by decide +kernel

private theorem box12133_15_gram208_run : box12133_15_gram207_left.bind (run row12133Orientation.signs 3 0x403143818031) = box12133_15_gram208_run0 :=
  box12133_15_gram208_run0_eq

private def box12133_15_gram208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram208_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram208_left : Option (Grid 12) := box12133_15_gram208_leftRows.map Grid.ofRows
private theorem box12133_15_gram208_left_eq : splitChild? row12133Orientation.signs box12133_15_gram208_run0 0 0 4 8 (87531001520567) false = box12133_15_gram208_left := by decide +kernel

private def box12133_15_gram208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram208_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram208_right : Option (Grid 12) := box12133_15_gram208_rightRows.map Grid.ofRows
private theorem box12133_15_gram208_right_eq : splitChild? row12133Orientation.signs box12133_15_gram208_run0 0 0 4 8 (87531001520567) true = box12133_15_gram208_right := by decide +kernel

private def box12133_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram208_left.bind (run row12133Orientation.signs 32 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a154b85398ba85b3849384518343b1b5a15398ba8551a4b3849384518343b1ba419031403154b853989384b184b580b498b198ba84b3849184b08443814081a841))).map Grid.toRows)
private def box12133_15_gram209_run0 : Option (Grid 12) := box12133_15_gram209_run0Rows.map Grid.ofRows
private theorem box12133_15_gram209_run0_eq : (box12133_15_gram208_left.bind (run row12133Orientation.signs 32 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a154b85398ba85b3849384518343b1b5a15398ba8551a4b3849384518343b1ba419031403154b853989384b184b580b498b198ba84b3849184b08443814081a841)) = box12133_15_gram209_run0 := by decide +kernel

private def box12133_15_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram209_run0.bind (run row12133Orientation.signs 32 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a1))).map Grid.toRows)
private def box12133_15_gram209_run32 : Option (Grid 12) := box12133_15_gram209_run32Rows.map Grid.ofRows
private theorem box12133_15_gram209_run32_eq : (box12133_15_gram209_run0.bind (run row12133Orientation.signs 32 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a1)) = box12133_15_gram209_run32 := by decide +kernel

private def box12133_15_gram209_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram209_run32.bind (run row12133Orientation.signs 18 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a4))).map Grid.toRows)
private def box12133_15_gram209_run64 : Option (Grid 12) := box12133_15_gram209_run64Rows.map Grid.ofRows
private theorem box12133_15_gram209_run64_eq : (box12133_15_gram209_run32.bind (run row12133Orientation.signs 18 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a4)) = box12133_15_gram209_run64 := by decide +kernel

private theorem box12133_15_gram209_run : box12133_15_gram208_left.bind (run row12133Orientation.signs 82 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a154b85398ba85b3849384518343b1b5a15398ba8551a4b3849384518343b1ba419031403154b853989384b184b580b498b198ba84b3849184b08443814081a841) = box12133_15_gram209_run64 :=
  run_from_eq row12133Orientation.signs 32 50 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a154b85398ba85b3849384518343b1b5a15398ba8551a4b3849384518343b1ba419031403154b853989384b184b580b498b198ba84b3849184b08443814081a841 box12133_15_gram209_run0_eq (run_from_eq row12133Orientation.signs 32 18 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a1 box12133_15_gram209_run32_eq (box12133_15_gram209_run64_eq))

def box12133_15_gram209 : Tree 12 := .close 82 0xb32121303210b1a421a4b38442b3b1a243b1b2a1ba51a2514251ba412130321021bab1a451a4518354a1b2a1ba51a251531054b8b1a451a45183b5a1ba51531054b8509851a490845183b5a1ba514031531054b85398509851a493849084518343b1b5a154b85398ba85b3849384518343b1b5a15398ba8551a4b3849384518343b1ba419031403154b853989384b184b580b498b198ba84b3849184b08443814081a841
private theorem box12133_15_gram209_checked : box12133_15_gram209.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram208_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram209_run (by decide +kernel)

private def box12133_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram208_right.bind (run row12133Orientation.signs 22 0x54b8b5a151835398ba85938443b1b58053805098b384b0849084ba419031b498b198ba84918443814081a841))).map Grid.toRows)
private def box12133_15_gram210_run0 : Option (Grid 12) := box12133_15_gram210_run0Rows.map Grid.ofRows
private theorem box12133_15_gram210_run0_eq : (box12133_15_gram208_right.bind (run row12133Orientation.signs 22 0x54b8b5a151835398ba85938443b1b58053805098b384b0849084ba419031b498b198ba84918443814081a841)) = box12133_15_gram210_run0 := by decide +kernel

private theorem box12133_15_gram210_run : box12133_15_gram208_right.bind (run row12133Orientation.signs 22 0x54b8b5a151835398ba85938443b1b58053805098b384b0849084ba419031b498b198ba84918443814081a841) = box12133_15_gram210_run0 :=
  box12133_15_gram210_run0_eq

private def box12133_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram210_run0 0 0 1 10 (63593088021571) false).map Grid.toRows)
private def box12133_15_gram210_left : Option (Grid 12) := box12133_15_gram210_leftRows.map Grid.ofRows
private theorem box12133_15_gram210_left_eq : splitChild? row12133Orientation.signs box12133_15_gram210_run0 0 0 1 10 (63593088021571) false = box12133_15_gram210_left := by decide +kernel

private def box12133_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram210_run0 0 0 1 10 (63593088021571) true).map Grid.toRows)
private def box12133_15_gram210_right : Option (Grid 12) := box12133_15_gram210_rightRows.map Grid.ofRows
private theorem box12133_15_gram210_right_eq : splitChild? row12133Orientation.signs box12133_15_gram210_run0 0 0 1 10 (63593088021571) true = box12133_15_gram210_right := by decide +kernel

private def box12133_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram210_left.bind (run row12133Orientation.signs 32 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b8ba85b5a142a1ba41a841))).map Grid.toRows)
private def box12133_15_gram211_run0 : Option (Grid 12) := box12133_15_gram211_run0Rows.map Grid.ofRows
private theorem box12133_15_gram211_run0_eq : (box12133_15_gram210_left.bind (run row12133Orientation.signs 32 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b8ba85b5a142a1ba41a841)) = box12133_15_gram211_run0 := by decide +kernel

private def box12133_15_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram211_run0.bind (run row12133Orientation.signs 27 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b8))).map Grid.toRows)
private def box12133_15_gram211_run32 : Option (Grid 12) := box12133_15_gram211_run32Rows.map Grid.ofRows
private theorem box12133_15_gram211_run32_eq : (box12133_15_gram211_run0.bind (run row12133Orientation.signs 27 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b8)) = box12133_15_gram211_run32 := by decide +kernel

private theorem box12133_15_gram211_run : box12133_15_gram210_left.bind (run row12133Orientation.signs 59 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b8ba85b5a142a1ba41a841) = box12133_15_gram211_run32 :=
  run_from_eq row12133Orientation.signs 32 27 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b8ba85b5a142a1ba41a841 box12133_15_gram211_run0_eq (box12133_15_gram211_run32_eq)

private def box12133_15_gram211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram211_run32 0 0 1 8 (176709175010836) false).map Grid.toRows)
private def box12133_15_gram211_left : Option (Grid 12) := box12133_15_gram211_leftRows.map Grid.ofRows
private theorem box12133_15_gram211_left_eq : splitChild? row12133Orientation.signs box12133_15_gram211_run32 0 0 1 8 (176709175010836) false = box12133_15_gram211_left := by decide +kernel

private def box12133_15_gram211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram211_run32 0 0 1 8 (176709175010836) true).map Grid.toRows)
private def box12133_15_gram211_right : Option (Grid 12) := box12133_15_gram211_rightRows.map Grid.ofRows
private theorem box12133_15_gram211_right_eq : splitChild? row12133Orientation.signs box12133_15_gram211_run32 0 0 1 8 (176709175010836) true = box12133_15_gram211_right := by decide +kernel

private def box12133_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram211_left.bind (run row12133Orientation.signs 17 0x32b12130321021b772b6b243b7a1ba51b73132404210b19851989184438140818031))).map Grid.toRows)
private def box12133_15_gram212_run0 : Option (Grid 12) := box12133_15_gram212_run0Rows.map Grid.ofRows
private theorem box12133_15_gram212_run0_eq : (box12133_15_gram211_left.bind (run row12133Orientation.signs 17 0x32b12130321021b772b6b243b7a1ba51b73132404210b19851989184438140818031)) = box12133_15_gram212_run0 := by decide +kernel

private theorem box12133_15_gram212_run : box12133_15_gram211_left.bind (run row12133Orientation.signs 17 0x32b12130321021b772b6b243b7a1ba51b73132404210b19851989184438140818031) = box12133_15_gram212_run0 :=
  box12133_15_gram212_run0_eq

def box12133_15_gram212 : Tree 12 := .close 17 0x32b12130321021b772b6b243b7a1ba51b73132404210b19851989184438140818031
private theorem box12133_15_gram212_checked : box12133_15_gram212.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram211_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram212_run (by decide +kernel)

private def box12133_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram211_right.bind (run row12133Orientation.signs 32 0xb13232b1b2a1ba51a251ba4121303210519821b772b6b7a6b1a4b38443b1b7a1b2a1ba51a251ba419580b19851985098a6b7b7a651a4b38491849084438140818031))).map Grid.toRows)
private def box12133_15_gram213_run0 : Option (Grid 12) := box12133_15_gram213_run0Rows.map Grid.ofRows
private theorem box12133_15_gram213_run0_eq : (box12133_15_gram211_right.bind (run row12133Orientation.signs 32 0xb13232b1b2a1ba51a251ba4121303210519821b772b6b7a6b1a4b38443b1b7a1b2a1ba51a251ba419580b19851985098a6b7b7a651a4b38491849084438140818031)) = box12133_15_gram213_run0 := by decide +kernel

private def box12133_15_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram213_run0.bind (run row12133Orientation.signs 1 0xb132))).map Grid.toRows)
private def box12133_15_gram213_run32 : Option (Grid 12) := box12133_15_gram213_run32Rows.map Grid.ofRows
private theorem box12133_15_gram213_run32_eq : (box12133_15_gram213_run0.bind (run row12133Orientation.signs 1 0xb132)) = box12133_15_gram213_run32 := by decide +kernel

private theorem box12133_15_gram213_run : box12133_15_gram211_right.bind (run row12133Orientation.signs 33 0xb13232b1b2a1ba51a251ba4121303210519821b772b6b7a6b1a4b38443b1b7a1b2a1ba51a251ba419580b19851985098a6b7b7a651a4b38491849084438140818031) = box12133_15_gram213_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0xb13232b1b2a1ba51a251ba4121303210519821b772b6b7a6b1a4b38443b1b7a1b2a1ba51a251ba419580b19851985098a6b7b7a651a4b38491849084438140818031 box12133_15_gram213_run0_eq (box12133_15_gram213_run32_eq)

def box12133_15_gram213 : Tree 12 := .close 33 0xb13232b1b2a1ba51a251ba4121303210519821b772b6b7a6b1a4b38443b1b7a1b2a1ba51a251ba419580b19851985098a6b7b7a651a4b38491849084438140818031
private theorem box12133_15_gram213_checked : box12133_15_gram213.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram211_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram213_run (by decide +kernel)

def box12133_15_gram211 : Tree 12 := .split 59 0x95b854b8a6b7b7a6b7a1b5a1ba51ba41b1a451a45183ba51531054b85098b1a451a4b5a1ba5195b854b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a45183b5a1ba51531054b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b851a4b5a154b8ba85b5a142a1ba41a841 1 8 (176709175010836) box12133_15_gram212 box12133_15_gram213
private theorem box12133_15_gram211_checked : box12133_15_gram211.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram210_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram211_run box12133_15_gram211_left_eq box12133_15_gram211_right_eq box12133_15_gram212_checked box12133_15_gram213_checked

private def box12133_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram210_right.bind (run row12133Orientation.signs 24 0xb1a2a2b1a251b2312130321021b5b1a451a4b5a1b2a1ba4154b8ba85a8b4b1a451a4b5a154b8ba8551a4b5a1ba41a841))).map Grid.toRows)
private def box12133_15_gram214_run0 : Option (Grid 12) := box12133_15_gram214_run0Rows.map Grid.ofRows
private theorem box12133_15_gram214_run0_eq : (box12133_15_gram210_right.bind (run row12133Orientation.signs 24 0xb1a2a2b1a251b2312130321021b5b1a451a4b5a1b2a1ba4154b8ba85a8b4b1a451a4b5a154b8ba8551a4b5a1ba41a841)) = box12133_15_gram214_run0 := by decide +kernel

private theorem box12133_15_gram214_run : box12133_15_gram210_right.bind (run row12133Orientation.signs 24 0xb1a2a2b1a251b2312130321021b5b1a451a4b5a1b2a1ba4154b8ba85a8b4b1a451a4b5a154b8ba8551a4b5a1ba41a841) = box12133_15_gram214_run0 :=
  box12133_15_gram214_run0_eq

def box12133_15_gram214 : Tree 12 := .close 24 0xb1a2a2b1a251b2312130321021b5b1a451a4b5a1b2a1ba4154b8ba85a8b4b1a451a4b5a154b8ba8551a4b5a1ba41a841
private theorem box12133_15_gram214_checked : box12133_15_gram214.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram210_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram214_run (by decide +kernel)

def box12133_15_gram210 : Tree 12 := .split 22 0x54b8b5a151835398ba85938443b1b58053805098b384b0849084ba419031b498b198ba84918443814081a841 1 10 (63593088021571) box12133_15_gram211 box12133_15_gram214
private theorem box12133_15_gram210_checked : box12133_15_gram210.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram208_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram210_run box12133_15_gram210_left_eq box12133_15_gram210_right_eq box12133_15_gram211_checked box12133_15_gram214_checked

def box12133_15_gram208 : Tree 12 := .split 3 0x403143818031 4 8 (87531001520567) box12133_15_gram209 box12133_15_gram210
private theorem box12133_15_gram208_checked : box12133_15_gram208.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram207_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram208_run box12133_15_gram208_left_eq box12133_15_gram208_right_eq box12133_15_gram209_checked box12133_15_gram210_checked

private def box12133_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram207_right.bind (run row12133Orientation.signs 14 0xb580b04343b14031b38443b190414031b198b3849184438140818031))).map Grid.toRows)
private def box12133_15_gram215_run0 : Option (Grid 12) := box12133_15_gram215_run0Rows.map Grid.ofRows
private theorem box12133_15_gram215_run0_eq : (box12133_15_gram207_right.bind (run row12133Orientation.signs 14 0xb580b04343b14031b38443b190414031b198b3849184438140818031)) = box12133_15_gram215_run0 := by decide +kernel

private theorem box12133_15_gram215_run : box12133_15_gram207_right.bind (run row12133Orientation.signs 14 0xb580b04343b14031b38443b190414031b198b3849184438140818031) = box12133_15_gram215_run0 :=
  box12133_15_gram215_run0_eq

private def box12133_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram215_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram215_left : Option (Grid 12) := box12133_15_gram215_leftRows.map Grid.ofRows
private theorem box12133_15_gram215_left_eq : splitChild? row12133Orientation.signs box12133_15_gram215_run0 0 0 4 8 (87531001520567) false = box12133_15_gram215_left := by decide +kernel

private def box12133_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram215_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram215_right : Option (Grid 12) := box12133_15_gram215_rightRows.map Grid.ofRows
private theorem box12133_15_gram215_right_eq : splitChild? row12133Orientation.signs box12133_15_gram215_run0 0 0 4 8 (87531001520567) true = box12133_15_gram215_right := by decide +kernel

private def box12133_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram215_left.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1ba51ba41b1985198ba8551a4ba94814343b1a941a841b58054b8b498b198b3849184b0848143))).map Grid.toRows)
private def box12133_15_gram216_run0 : Option (Grid 12) := box12133_15_gram216_run0Rows.map Grid.ofRows
private theorem box12133_15_gram216_run0_eq : (box12133_15_gram215_left.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1ba51ba41b1985198ba8551a4ba94814343b1a941a841b58054b8b498b198b3849184b0848143)) = box12133_15_gram216_run0 := by decide +kernel

private theorem box12133_15_gram216_run : box12133_15_gram215_left.bind (run row12133Orientation.signs 23 0x108551a454b8b5a1ba51ba41b1985198ba8551a4ba94814343b1a941a841b58054b8b498b198b3849184b0848143) = box12133_15_gram216_run0 :=
  box12133_15_gram216_run0_eq

def box12133_15_gram216 : Tree 12 := .close 23 0x108551a454b8b5a1ba51ba41b1985198ba8551a4ba94814343b1a941a841b58054b8b498b198b3849184b0848143
private theorem box12133_15_gram216_checked : box12133_15_gram216.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram215_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram216_run (by decide +kernel)

private def box12133_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram215_right.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b851a49384b5a154b8ba8551a45183b580538054b853985098b04343b14031b580b38493849084b04343b1ba414031ba84b384b18443b1b498b198b3849184a841))).map Grid.toRows)
private def box12133_15_gram217_run0 : Option (Grid 12) := box12133_15_gram217_run0Rows.map Grid.ofRows
private theorem box12133_15_gram217_run0_eq : (box12133_15_gram215_right.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b851a49384b5a154b8ba8551a45183b580538054b853985098b04343b14031b580b38493849084b04343b1ba414031ba84b384b18443b1b498b198b3849184a841)) = box12133_15_gram217_run0 := by decide +kernel

private def box12133_15_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram217_run0.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b8))).map Grid.toRows)
private def box12133_15_gram217_run32 : Option (Grid 12) := box12133_15_gram217_run32Rows.map Grid.ofRows
private theorem box12133_15_gram217_run32_eq : (box12133_15_gram217_run0.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b8)) = box12133_15_gram217_run32 := by decide +kernel

private def box12133_15_gram217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram217_run32.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280))).map Grid.toRows)
private def box12133_15_gram217_run64 : Option (Grid 12) := box12133_15_gram217_run64Rows.map Grid.ofRows
private theorem box12133_15_gram217_run64_eq : (box12133_15_gram217_run32.bind (run row12133Orientation.signs 32 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280)) = box12133_15_gram217_run64 := by decide +kernel

private def box12133_15_gram217_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram217_run64.bind (run row12133Orientation.signs 2 0xa1b2a2b1))).map Grid.toRows)
private def box12133_15_gram217_run96 : Option (Grid 12) := box12133_15_gram217_run96Rows.map Grid.ofRows
private theorem box12133_15_gram217_run96_eq : (box12133_15_gram217_run64.bind (run row12133Orientation.signs 2 0xa1b2a2b1)) = box12133_15_gram217_run96 := by decide +kernel

private theorem box12133_15_gram217_run : box12133_15_gram215_right.bind (run row12133Orientation.signs 98 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b851a49384b5a154b8ba8551a45183b580538054b853985098b04343b14031b580b38493849084b04343b1ba414031ba84b384b18443b1b498b198b3849184a841) = box12133_15_gram217_run96 :=
  run_from_eq row12133Orientation.signs 32 66 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b851a49384b5a154b8ba8551a45183b580538054b853985098b04343b14031b580b38493849084b04343b1ba414031ba84b384b18443b1b498b198b3849184a841 box12133_15_gram217_run0_eq (run_from_eq row12133Orientation.signs 32 34 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b8 box12133_15_gram217_run32_eq (run_from_eq row12133Orientation.signs 32 2 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280 box12133_15_gram217_run64_eq (box12133_15_gram217_run96_eq)))

def box12133_15_gram217 : Tree 12 := .close 98 0xa1b2a2b1b2a1ba51a251ba412130321051b821b5a1b4b1a451a45183b5a1b2a1ba51a251ba412130531054b853983295a1b4b1a451a49384518343b1b5a1ba51ba419280531095b854b853985098b1a451a4b38493849084518343b1b5a1ba51ba4154b85398b1a451a49384518343b1b5a1ba51ba4154b85398b1a451a4b5a1ba5154b851a49384b5a154b8ba8551a45183b580538054b853985098b04343b14031b580b38493849084b04343b1ba414031ba84b384b18443b1b498b198b3849184a841
private theorem box12133_15_gram217_checked : box12133_15_gram217.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram215_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram217_run (by decide +kernel)

def box12133_15_gram215 : Tree 12 := .split 14 0xb580b04343b14031b38443b190414031b198b3849184438140818031 4 8 (87531001520567) box12133_15_gram216 box12133_15_gram217
private theorem box12133_15_gram215_checked : box12133_15_gram215.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram207_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram215_run box12133_15_gram215_left_eq box12133_15_gram215_right_eq box12133_15_gram216_checked box12133_15_gram217_checked

def box12133_15_gram207 : Tree 12 := .split 0 0x0 1 8 (187705735890370) box12133_15_gram208 box12133_15_gram215
theorem box12133_15_gram207_checked : box12133_15_gram207.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram179_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram207_run box12133_15_gram207_left_eq box12133_15_gram207_right_eq box12133_15_gram208_checked box12133_15_gram215_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
