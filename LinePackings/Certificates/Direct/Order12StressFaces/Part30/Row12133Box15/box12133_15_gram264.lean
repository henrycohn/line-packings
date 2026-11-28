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
private def box12133_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram218_right.bind (run row12133Orientation.signs 1 0x8431))).map Grid.toRows)
private def box12133_15_gram264_run0 : Option (Grid 12) := box12133_15_gram264_run0Rows.map Grid.ofRows
private theorem box12133_15_gram264_run0_eq : (box12133_15_gram218_right.bind (run row12133Orientation.signs 1 0x8431)) = box12133_15_gram264_run0 := by decide +kernel

private theorem box12133_15_gram264_run : box12133_15_gram218_right.bind (run row12133Orientation.signs 1 0x8431) = box12133_15_gram264_run0 :=
  box12133_15_gram264_run0_eq

private def box12133_15_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram264_run0 0 0 4 8 (70360214147076) false).map Grid.toRows)
private def box12133_15_gram264_left : Option (Grid 12) := box12133_15_gram264_leftRows.map Grid.ofRows
private theorem box12133_15_gram264_left_eq : splitChild? row12133Orientation.signs box12133_15_gram264_run0 0 0 4 8 (70360214147076) false = box12133_15_gram264_left := by decide +kernel

private def box12133_15_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram264_run0 0 0 4 8 (70360214147076) true).map Grid.toRows)
private def box12133_15_gram264_right : Option (Grid 12) := box12133_15_gram264_rightRows.map Grid.ofRows
private theorem box12133_15_gram264_right_eq : splitChild? row12133Orientation.signs box12133_15_gram264_run0 0 0 4 8 (70360214147076) true = box12133_15_gram264_right := by decide +kernel

private def box12133_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram264_left.bind (run row12133Orientation.signs 13 0xb580b0318031b19881434381b18481434381b498918481434381))).map Grid.toRows)
private def box12133_15_gram265_run0 : Option (Grid 12) := box12133_15_gram265_run0Rows.map Grid.ofRows
private theorem box12133_15_gram265_run0_eq : (box12133_15_gram264_left.bind (run row12133Orientation.signs 13 0xb580b0318031b19881434381b18481434381b498918481434381)) = box12133_15_gram265_run0 := by decide +kernel

private theorem box12133_15_gram265_run : box12133_15_gram264_left.bind (run row12133Orientation.signs 13 0xb580b0318031b19881434381b18481434381b498918481434381) = box12133_15_gram265_run0 :=
  box12133_15_gram265_run0_eq

private def box12133_15_gram265_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram265_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram265_left : Option (Grid 12) := box12133_15_gram265_leftRows.map Grid.ofRows
private theorem box12133_15_gram265_left_eq : splitChild? row12133Orientation.signs box12133_15_gram265_run0 0 0 1 10 (97309804089540) false = box12133_15_gram265_left := by decide +kernel

private def box12133_15_gram265_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram265_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram265_right : Option (Grid 12) := box12133_15_gram265_rightRows.map Grid.ofRows
private theorem box12133_15_gram265_right_eq : splitChild? row12133Orientation.signs box12133_15_gram265_run0 0 0 1 10 (97309804089540) true = box12133_15_gram265_right := by decide +kernel

private theorem box12133_15_gram266_run : box12133_15_gram265_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram265_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram265_left

private def box12133_15_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram265_left 0 0 4 8 (53189426773585) false).map Grid.toRows)
private def box12133_15_gram266_left : Option (Grid 12) := box12133_15_gram266_leftRows.map Grid.ofRows
private theorem box12133_15_gram266_left_eq : splitChild? row12133Orientation.signs box12133_15_gram265_left 0 0 4 8 (53189426773585) false = box12133_15_gram266_left := by decide +kernel

private def box12133_15_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram265_left 0 0 4 8 (53189426773585) true).map Grid.toRows)
private def box12133_15_gram266_right : Option (Grid 12) := box12133_15_gram266_rightRows.map Grid.ofRows
private theorem box12133_15_gram266_right_eq : splitChild? row12133Orientation.signs box12133_15_gram265_left 0 0 4 8 (53189426773585) true = box12133_15_gram266_right := by decide +kernel

private def box12133_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram266_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_15_gram267_run0 : Option (Grid 12) := box12133_15_gram267_run0Rows.map Grid.ofRows
private theorem box12133_15_gram267_run0_eq : (box12133_15_gram266_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_15_gram267_run0 := by decide +kernel

private theorem box12133_15_gram267_run : box12133_15_gram266_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_15_gram267_run0 :=
  box12133_15_gram267_run0_eq

def box12133_15_gram267 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_15_gram267_checked : box12133_15_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram266_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram267_run (by decide +kernel)

private def box12133_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram266_right.bind (run row12133Orientation.signs 17 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b384b1845183a84154b8b498))).map Grid.toRows)
private def box12133_15_gram268_run0 : Option (Grid 12) := box12133_15_gram268_run0Rows.map Grid.ofRows
private theorem box12133_15_gram268_run0_eq : (box12133_15_gram266_right.bind (run row12133Orientation.signs 17 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b384b1845183a84154b8b498)) = box12133_15_gram268_run0 := by decide +kernel

private theorem box12133_15_gram268_run : box12133_15_gram266_right.bind (run row12133Orientation.signs 17 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b384b1845183a84154b8b498) = box12133_15_gram268_run0 :=
  box12133_15_gram268_run0_eq

def box12133_15_gram268 : Tree 12 := .close 17 0x51a4518354b85398938443b1b5a1ba41ba8551a4ba84b384b1845183a84154b8b498
private theorem box12133_15_gram268_checked : box12133_15_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram266_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram268_run (by decide +kernel)

def box12133_15_gram266 : Tree 12 := .split 0 0x0 4 8 (53189426773585) box12133_15_gram267 box12133_15_gram268
private theorem box12133_15_gram266_checked : box12133_15_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram265_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram266_run box12133_15_gram266_left_eq box12133_15_gram266_right_eq box12133_15_gram267_checked box12133_15_gram268_checked

private theorem box12133_15_gram269_run : box12133_15_gram265_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram265_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram265_right

private def box12133_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram265_right 0 0 4 8 (53189426773585) false).map Grid.toRows)
private def box12133_15_gram269_left : Option (Grid 12) := box12133_15_gram269_leftRows.map Grid.ofRows
private theorem box12133_15_gram269_left_eq : splitChild? row12133Orientation.signs box12133_15_gram265_right 0 0 4 8 (53189426773585) false = box12133_15_gram269_left := by decide +kernel

private def box12133_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram265_right 0 0 4 8 (53189426773585) true).map Grid.toRows)
private def box12133_15_gram269_right : Option (Grid 12) := box12133_15_gram269_rightRows.map Grid.ofRows
private theorem box12133_15_gram269_right_eq : splitChild? row12133Orientation.signs box12133_15_gram265_right 0 0 4 8 (53189426773585) true = box12133_15_gram269_right := by decide +kernel

private def box12133_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram269_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_15_gram270_run0 : Option (Grid 12) := box12133_15_gram270_run0Rows.map Grid.ofRows
private theorem box12133_15_gram270_run0_eq : (box12133_15_gram269_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_15_gram270_run0 := by decide +kernel

private theorem box12133_15_gram270_run : box12133_15_gram269_left.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_15_gram270_run0 :=
  box12133_15_gram270_run0_eq

def box12133_15_gram270 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_15_gram270_checked : box12133_15_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram270_run (by decide +kernel)

private def box12133_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram269_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_15_gram271_run0 : Option (Grid 12) := box12133_15_gram271_run0Rows.map Grid.ofRows
private theorem box12133_15_gram271_run0_eq : (box12133_15_gram269_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_15_gram271_run0 := by decide +kernel

private theorem box12133_15_gram271_run : box12133_15_gram269_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_15_gram271_run0 :=
  box12133_15_gram271_run0_eq

def box12133_15_gram271 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_15_gram271_checked : box12133_15_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram269_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram271_run (by decide +kernel)

def box12133_15_gram269 : Tree 12 := .split 0 0x0 4 8 (53189426773585) box12133_15_gram270 box12133_15_gram271
private theorem box12133_15_gram269_checked : box12133_15_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram265_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram269_run box12133_15_gram269_left_eq box12133_15_gram269_right_eq box12133_15_gram270_checked box12133_15_gram271_checked

def box12133_15_gram265 : Tree 12 := .split 13 0xb580b0318031b19881434381b18481434381b498918481434381 1 10 (97309804089540) box12133_15_gram266 box12133_15_gram269
private theorem box12133_15_gram265_checked : box12133_15_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram264_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram265_run box12133_15_gram265_left_eq box12133_15_gram265_right_eq box12133_15_gram266_checked box12133_15_gram269_checked

private def box12133_15_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram264_right.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_15_gram272_run0 : Option (Grid 12) := box12133_15_gram272_run0Rows.map Grid.ofRows
private theorem box12133_15_gram272_run0_eq : (box12133_15_gram264_right.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_15_gram272_run0 := by decide +kernel

private theorem box12133_15_gram272_run : box12133_15_gram264_right.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_15_gram272_run0 :=
  box12133_15_gram272_run0_eq

private def box12133_15_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram272_run0 0 0 1 10 (97309804089540) false).map Grid.toRows)
private def box12133_15_gram272_left : Option (Grid 12) := box12133_15_gram272_leftRows.map Grid.ofRows
private theorem box12133_15_gram272_left_eq : splitChild? row12133Orientation.signs box12133_15_gram272_run0 0 0 1 10 (97309804089540) false = box12133_15_gram272_left := by decide +kernel

private def box12133_15_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram272_run0 0 0 1 10 (97309804089540) true).map Grid.toRows)
private def box12133_15_gram272_right : Option (Grid 12) := box12133_15_gram272_rightRows.map Grid.ofRows
private theorem box12133_15_gram272_right_eq : splitChild? row12133Orientation.signs box12133_15_gram272_run0 0 0 1 10 (97309804089540) true = box12133_15_gram272_right := by decide +kernel

private theorem box12133_15_gram273_run : box12133_15_gram272_left.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram272_left :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram272_left

private def box12133_15_gram273_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram272_left 0 0 1 8 (187705735890370) false).map Grid.toRows)
private def box12133_15_gram273_left : Option (Grid 12) := box12133_15_gram273_leftRows.map Grid.ofRows
private theorem box12133_15_gram273_left_eq : splitChild? row12133Orientation.signs box12133_15_gram272_left 0 0 1 8 (187705735890370) false = box12133_15_gram273_left := by decide +kernel

private def box12133_15_gram273_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram272_left 0 0 1 8 (187705735890370) true).map Grid.toRows)
private def box12133_15_gram273_right : Option (Grid 12) := box12133_15_gram273_rightRows.map Grid.ofRows
private theorem box12133_15_gram273_right_eq : splitChild? row12133Orientation.signs box12133_15_gram272_left 0 0 1 8 (187705735890370) true = box12133_15_gram273_right := by decide +kernel

private def box12133_15_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram273_left.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_15_gram274_run0 : Option (Grid 12) := box12133_15_gram274_run0Rows.map Grid.ofRows
private theorem box12133_15_gram274_run0_eq : (box12133_15_gram273_left.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_15_gram274_run0 := by decide +kernel

private theorem box12133_15_gram274_run : box12133_15_gram273_left.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_15_gram274_run0 :=
  box12133_15_gram274_run0_eq

private def box12133_15_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram274_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram274_left : Option (Grid 12) := box12133_15_gram274_leftRows.map Grid.ofRows
private theorem box12133_15_gram274_left_eq : splitChild? row12133Orientation.signs box12133_15_gram274_run0 0 0 4 8 (87531001520567) false = box12133_15_gram274_left := by decide +kernel

private def box12133_15_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram274_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram274_right : Option (Grid 12) := box12133_15_gram274_rightRows.map Grid.ofRows
private theorem box12133_15_gram274_right_eq : splitChild? row12133Orientation.signs box12133_15_gram274_run0 0 0 4 8 (87531001520567) true = box12133_15_gram274_right := by decide +kernel

private def box12133_15_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram274_left.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1b1a451a45183ba4154b8b498b198ba85ba84b184a841))).map Grid.toRows)
private def box12133_15_gram275_run0 : Option (Grid 12) := box12133_15_gram275_run0Rows.map Grid.ofRows
private theorem box12133_15_gram275_run0_eq : (box12133_15_gram274_left.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1b1a451a45183ba4154b8b498b198ba85ba84b184a841)) = box12133_15_gram275_run0 := by decide +kernel

private theorem box12133_15_gram275_run : box12133_15_gram274_left.bind (run row12133Orientation.signs 15 0x108551a454b8b5a1b1a451a45183ba4154b8b498b198ba85ba84b184a841) = box12133_15_gram275_run0 :=
  box12133_15_gram275_run0_eq

def box12133_15_gram275 : Tree 12 := .close 15 0x108551a454b8b5a1b1a451a45183ba4154b8b498b198ba85ba84b184a841
private theorem box12133_15_gram275_checked : box12133_15_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram274_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram275_run (by decide +kernel)

private def box12133_15_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram274_right.bind (run row12133Orientation.signs 32 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1a951ba4151ba54b8ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85b1a45183b580b4985398b198ba85ba8493849184b08443814081a841))).map Grid.toRows)
private def box12133_15_gram276_run0 : Option (Grid 12) := box12133_15_gram276_run0Rows.map Grid.ofRows
private theorem box12133_15_gram276_run0_eq : (box12133_15_gram274_right.bind (run row12133Orientation.signs 32 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1a951ba4151ba54b8ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85b1a45183b580b4985398b198ba85ba8493849184b08443814081a841)) = box12133_15_gram276_run0 := by decide +kernel

private def box12133_15_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram276_run0.bind (run row12133Orientation.signs 14 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1))).map Grid.toRows)
private def box12133_15_gram276_run32 : Option (Grid 12) := box12133_15_gram276_run32Rows.map Grid.ofRows
private theorem box12133_15_gram276_run32_eq : (box12133_15_gram276_run0.bind (run row12133Orientation.signs 14 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1)) = box12133_15_gram276_run32 := by decide +kernel

private theorem box12133_15_gram276_run : box12133_15_gram274_right.bind (run row12133Orientation.signs 46 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1a951ba4151ba54b8ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85b1a45183b580b4985398b198ba85ba8493849184b08443814081a841) = box12133_15_gram276_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1a951ba4151ba54b8ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85b1a45183b580b4985398b198ba85ba8493849184b08443814081a841 box12133_15_gram276_run0_eq (box12133_15_gram276_run32_eq)

def box12133_15_gram276 : Tree 12 := .close 46 0x51ba51a9a9b895b8b5a8a8b5ba85a9b4a8b4a1b491a451a4a8b1b5a1a951ba4151ba54b8ba85a8b4a1b4b5a4b1a451a4ba4154b8ba85a8b4b1a4b5a1ba41ba85b1a45183b580b4985398b198ba85ba8493849184b08443814081a841
private theorem box12133_15_gram276_checked : box12133_15_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram274_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram276_run (by decide +kernel)

def box12133_15_gram274 : Tree 12 := .split 4 0xb580b08440818031 4 8 (87531001520567) box12133_15_gram275 box12133_15_gram276
private theorem box12133_15_gram274_checked : box12133_15_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram273_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram274_run box12133_15_gram274_left_eq box12133_15_gram274_right_eq box12133_15_gram275_checked box12133_15_gram276_checked

private def box12133_15_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram273_right.bind (run row12133Orientation.signs 14 0x51a44031b580ba94b08443b1a9414031b198b3849184408343818031))).map Grid.toRows)
private def box12133_15_gram277_run0 : Option (Grid 12) := box12133_15_gram277_run0Rows.map Grid.ofRows
private theorem box12133_15_gram277_run0_eq : (box12133_15_gram273_right.bind (run row12133Orientation.signs 14 0x51a44031b580ba94b08443b1a9414031b198b3849184408343818031)) = box12133_15_gram277_run0 := by decide +kernel

private theorem box12133_15_gram277_run : box12133_15_gram273_right.bind (run row12133Orientation.signs 14 0x51a44031b580ba94b08443b1a9414031b198b3849184408343818031) = box12133_15_gram277_run0 :=
  box12133_15_gram277_run0_eq

private def box12133_15_gram277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram277_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram277_left : Option (Grid 12) := box12133_15_gram277_leftRows.map Grid.ofRows
private theorem box12133_15_gram277_left_eq : splitChild? row12133Orientation.signs box12133_15_gram277_run0 0 0 4 8 (87531001520567) false = box12133_15_gram277_left := by decide +kernel

private def box12133_15_gram277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram277_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram277_right : Option (Grid 12) := box12133_15_gram277_rightRows.map Grid.ofRows
private theorem box12133_15_gram277_right_eq : splitChild? row12133Orientation.signs box12133_15_gram277_run0 0 0 4 8 (87531001520567) true = box12133_15_gram277_right := by decide +kernel

private def box12133_15_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram277_left.bind (run row12133Orientation.signs 17 0xba41b1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b0848143a841))).map Grid.toRows)
private def box12133_15_gram278_run0 : Option (Grid 12) := box12133_15_gram278_run0Rows.map Grid.ofRows
private theorem box12133_15_gram278_run0_eq : (box12133_15_gram277_left.bind (run row12133Orientation.signs 17 0xba41b1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b0848143a841)) = box12133_15_gram278_run0 := by decide +kernel

private theorem box12133_15_gram278_run : box12133_15_gram277_left.bind (run row12133Orientation.signs 17 0xba41b1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b0848143a841) = box12133_15_gram278_run0 :=
  box12133_15_gram278_run0_eq

def box12133_15_gram278 : Tree 12 := .close 17 0xba41b1a5ba85b1a451a4ba41a841b58054b8b498b1985198ba859184b0848143a841
private theorem box12133_15_gram278_checked : box12133_15_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram277_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram278_run (by decide +kernel)

private def box12133_15_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram277_right.bind (run row12133Orientation.signs 18 0xba85a8b4a8b1b5a1ba4151b8ba85a8b4a1b4b1a4ba41b580b498b198ba859184b084a841))).map Grid.toRows)
private def box12133_15_gram279_run0 : Option (Grid 12) := box12133_15_gram279_run0Rows.map Grid.ofRows
private theorem box12133_15_gram279_run0_eq : (box12133_15_gram277_right.bind (run row12133Orientation.signs 18 0xba85a8b4a8b1b5a1ba4151b8ba85a8b4a1b4b1a4ba41b580b498b198ba859184b084a841)) = box12133_15_gram279_run0 := by decide +kernel

private theorem box12133_15_gram279_run : box12133_15_gram277_right.bind (run row12133Orientation.signs 18 0xba85a8b4a8b1b5a1ba4151b8ba85a8b4a1b4b1a4ba41b580b498b198ba859184b084a841) = box12133_15_gram279_run0 :=
  box12133_15_gram279_run0_eq

def box12133_15_gram279 : Tree 12 := .close 18 0xba85a8b4a8b1b5a1ba4151b8ba85a8b4a1b4b1a4ba41b580b498b198ba859184b084a841
private theorem box12133_15_gram279_checked : box12133_15_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram277_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram279_run (by decide +kernel)

def box12133_15_gram277 : Tree 12 := .split 14 0x51a44031b580ba94b08443b1a9414031b198b3849184408343818031 4 8 (87531001520567) box12133_15_gram278 box12133_15_gram279
private theorem box12133_15_gram277_checked : box12133_15_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram273_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram277_run box12133_15_gram277_left_eq box12133_15_gram277_right_eq box12133_15_gram278_checked box12133_15_gram279_checked

def box12133_15_gram273 : Tree 12 := .split 0 0x0 1 8 (187705735890370) box12133_15_gram274 box12133_15_gram277
private theorem box12133_15_gram273_checked : box12133_15_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram272_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram273_run box12133_15_gram273_left_eq box12133_15_gram273_right_eq box12133_15_gram274_checked box12133_15_gram277_checked

private def box12133_15_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram272_right.bind (run row12133Orientation.signs 2 0xba94a941))).map Grid.toRows)
private def box12133_15_gram280_run0 : Option (Grid 12) := box12133_15_gram280_run0Rows.map Grid.ofRows
private theorem box12133_15_gram280_run0_eq : (box12133_15_gram272_right.bind (run row12133Orientation.signs 2 0xba94a941)) = box12133_15_gram280_run0 := by decide +kernel

private theorem box12133_15_gram280_run : box12133_15_gram272_right.bind (run row12133Orientation.signs 2 0xba94a941) = box12133_15_gram280_run0 :=
  box12133_15_gram280_run0_eq

private def box12133_15_gram280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram280_run0 0 0 1 8 (187705735890370) false).map Grid.toRows)
private def box12133_15_gram280_left : Option (Grid 12) := box12133_15_gram280_leftRows.map Grid.ofRows
private theorem box12133_15_gram280_left_eq : splitChild? row12133Orientation.signs box12133_15_gram280_run0 0 0 1 8 (187705735890370) false = box12133_15_gram280_left := by decide +kernel

private def box12133_15_gram280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram280_run0 0 0 1 8 (187705735890370) true).map Grid.toRows)
private def box12133_15_gram280_right : Option (Grid 12) := box12133_15_gram280_rightRows.map Grid.ofRows
private theorem box12133_15_gram280_right_eq : splitChild? row12133Orientation.signs box12133_15_gram280_run0 0 0 1 8 (187705735890370) true = box12133_15_gram280_right := by decide +kernel

private def box12133_15_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram280_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_15_gram281_run0 : Option (Grid 12) := box12133_15_gram281_run0Rows.map Grid.ofRows
private theorem box12133_15_gram281_run0_eq : (box12133_15_gram280_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_15_gram281_run0 := by decide +kernel

private theorem box12133_15_gram281_run : box12133_15_gram280_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_15_gram281_run0 :=
  box12133_15_gram281_run0_eq

private def box12133_15_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram281_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram281_left : Option (Grid 12) := box12133_15_gram281_leftRows.map Grid.ofRows
private theorem box12133_15_gram281_left_eq : splitChild? row12133Orientation.signs box12133_15_gram281_run0 0 0 4 8 (87531001520567) false = box12133_15_gram281_left := by decide +kernel

private def box12133_15_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram281_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram281_right : Option (Grid 12) := box12133_15_gram281_rightRows.map Grid.ofRows
private theorem box12133_15_gram281_right_eq : splitChild? row12133Orientation.signs box12133_15_gram281_run0 0 0 4 8 (87531001520567) true = box12133_15_gram281_right := by decide +kernel

private def box12133_15_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram281_left.bind (run row12133Orientation.signs 14 0xb1a5ba85a1b4b5a4b1a451a45183ba4154b8b498b198ba85b184a841))).map Grid.toRows)
private def box12133_15_gram282_run0 : Option (Grid 12) := box12133_15_gram282_run0Rows.map Grid.ofRows
private theorem box12133_15_gram282_run0_eq : (box12133_15_gram281_left.bind (run row12133Orientation.signs 14 0xb1a5ba85a1b4b5a4b1a451a45183ba4154b8b498b198ba85b184a841)) = box12133_15_gram282_run0 := by decide +kernel

private theorem box12133_15_gram282_run : box12133_15_gram281_left.bind (run row12133Orientation.signs 14 0xb1a5ba85a1b4b5a4b1a451a45183ba4154b8b498b198ba85b184a841) = box12133_15_gram282_run0 :=
  box12133_15_gram282_run0_eq

def box12133_15_gram282 : Tree 12 := .close 14 0xb1a5ba85a1b4b5a4b1a451a45183ba4154b8b498b198ba85b184a841
private theorem box12133_15_gram282_checked : box12133_15_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram281_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram282_run (by decide +kernel)

private def box12133_15_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram281_right.bind (run row12133Orientation.signs 7 0x41b8b19881b4b1a4b498ba85a841))).map Grid.toRows)
private def box12133_15_gram283_run0 : Option (Grid 12) := box12133_15_gram283_run0Rows.map Grid.ofRows
private theorem box12133_15_gram283_run0_eq : (box12133_15_gram281_right.bind (run row12133Orientation.signs 7 0x41b8b19881b4b1a4b498ba85a841)) = box12133_15_gram283_run0 := by decide +kernel

private theorem box12133_15_gram283_run : box12133_15_gram281_right.bind (run row12133Orientation.signs 7 0x41b8b19881b4b1a4b498ba85a841) = box12133_15_gram283_run0 :=
  box12133_15_gram283_run0_eq

def box12133_15_gram283 : Tree 12 := .close 7 0x41b8b19881b4b1a4b498ba85a841
private theorem box12133_15_gram283_checked : box12133_15_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram281_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram283_run (by decide +kernel)

def box12133_15_gram281 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (87531001520567) box12133_15_gram282 box12133_15_gram283
private theorem box12133_15_gram281_checked : box12133_15_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram280_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram281_run box12133_15_gram281_left_eq box12133_15_gram281_right_eq box12133_15_gram282_checked box12133_15_gram283_checked

private def box12133_15_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram280_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a151a454b8b580ba41b031b1a4b38443b1ba71b198519891848031))).map Grid.toRows)
private def box12133_15_gram284_run0 : Option (Grid 12) := box12133_15_gram284_run0Rows.map Grid.ofRows
private theorem box12133_15_gram284_run0_eq : (box12133_15_gram280_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a151a454b8b580ba41b031b1a4b38443b1ba71b198519891848031)) = box12133_15_gram284_run0 := by decide +kernel

private theorem box12133_15_gram284_run : box12133_15_gram280_right.bind (run row12133Orientation.signs 17 0x108551a454b8b5a151a454b8b580ba41b031b1a4b38443b1ba71b198519891848031) = box12133_15_gram284_run0 :=
  box12133_15_gram284_run0_eq

def box12133_15_gram284 : Tree 12 := .close 17 0x108551a454b8b5a151a454b8b580ba41b031b1a4b38443b1ba71b198519891848031
private theorem box12133_15_gram284_checked : box12133_15_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram280_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram284_run (by decide +kernel)

def box12133_15_gram280 : Tree 12 := .split 2 0xba94a941 1 8 (187705735890370) box12133_15_gram281 box12133_15_gram284
private theorem box12133_15_gram280_checked : box12133_15_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram272_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram280_run box12133_15_gram280_left_eq box12133_15_gram280_right_eq box12133_15_gram281_checked box12133_15_gram284_checked

def box12133_15_gram272 : Tree 12 := .split 2 0xb4989184 1 10 (97309804089540) box12133_15_gram273 box12133_15_gram280
private theorem box12133_15_gram272_checked : box12133_15_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram264_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram272_run box12133_15_gram272_left_eq box12133_15_gram272_right_eq box12133_15_gram273_checked box12133_15_gram280_checked

def box12133_15_gram264 : Tree 12 := .split 1 0x8431 4 8 (70360214147076) box12133_15_gram265 box12133_15_gram272
theorem box12133_15_gram264_checked : box12133_15_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram218_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram264_run box12133_15_gram264_left_eq box12133_15_gram264_right_eq box12133_15_gram265_checked box12133_15_gram272_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
