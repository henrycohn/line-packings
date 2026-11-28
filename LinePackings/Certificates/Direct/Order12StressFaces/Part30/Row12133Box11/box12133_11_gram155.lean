module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box11.Bounds

/-! # Gram checks for row 12133 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram145_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_11_gram155_run0 : Option (Grid 12) := box12133_11_gram155_run0Rows.map Grid.ofRows
private theorem box12133_11_gram155_run0_eq : (box12133_11_gram145_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_11_gram155_run0 := by decide +kernel

private theorem box12133_11_gram155_run : box12133_11_gram145_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_11_gram155_run0 :=
  box12133_11_gram155_run0_eq

private def box12133_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram155_run0 0 0 1 10 (48336613357174) false).map Grid.toRows)
private def box12133_11_gram155_left : Option (Grid 12) := box12133_11_gram155_leftRows.map Grid.ofRows
private theorem box12133_11_gram155_left_eq : splitChild? row12133Orientation.signs box12133_11_gram155_run0 0 0 1 10 (48336613357174) false = box12133_11_gram155_left := by decide +kernel

private def box12133_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram155_run0 0 0 1 10 (48336613357174) true).map Grid.toRows)
private def box12133_11_gram155_right : Option (Grid 12) := box12133_11_gram155_rightRows.map Grid.ofRows
private theorem box12133_11_gram155_right_eq : splitChild? row12133Orientation.signs box12133_11_gram155_run0 0 0 1 10 (48336613357174) true = box12133_11_gram155_right := by decide +kernel

private def box12133_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram155_left.bind (run row12133Orientation.signs 2 0x74a142a1))).map Grid.toRows)
private def box12133_11_gram156_run0 : Option (Grid 12) := box12133_11_gram156_run0Rows.map Grid.ofRows
private theorem box12133_11_gram156_run0_eq : (box12133_11_gram155_left.bind (run row12133Orientation.signs 2 0x74a142a1)) = box12133_11_gram156_run0 := by decide +kernel

private theorem box12133_11_gram156_run : box12133_11_gram155_left.bind (run row12133Orientation.signs 2 0x74a142a1) = box12133_11_gram156_run0 :=
  box12133_11_gram156_run0_eq

private def box12133_11_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram156_run0 0 0 1 8 (185896485884338) false).map Grid.toRows)
private def box12133_11_gram156_left : Option (Grid 12) := box12133_11_gram156_leftRows.map Grid.ofRows
private theorem box12133_11_gram156_left_eq : splitChild? row12133Orientation.signs box12133_11_gram156_run0 0 0 1 8 (185896485884338) false = box12133_11_gram156_left := by decide +kernel

private def box12133_11_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram156_run0 0 0 1 8 (185896485884338) true).map Grid.toRows)
private def box12133_11_gram156_right : Option (Grid 12) := box12133_11_gram156_rightRows.map Grid.ofRows
private theorem box12133_11_gram156_right_eq : splitChild? row12133Orientation.signs box12133_11_gram156_run0 0 0 1 8 (185896485884338) true = box12133_11_gram156_right := by decide +kernel

private def box12133_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram156_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_11_gram157_run0 : Option (Grid 12) := box12133_11_gram157_run0Rows.map Grid.ofRows
private theorem box12133_11_gram157_run0_eq : (box12133_11_gram156_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_11_gram157_run0 := by decide +kernel

private theorem box12133_11_gram157_run : box12133_11_gram156_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_11_gram157_run0 :=
  box12133_11_gram157_run0_eq

private def box12133_11_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram157_run0 0 0 4 8 (84289668374427) false).map Grid.toRows)
private def box12133_11_gram157_left : Option (Grid 12) := box12133_11_gram157_leftRows.map Grid.ofRows
private theorem box12133_11_gram157_left_eq : splitChild? row12133Orientation.signs box12133_11_gram157_run0 0 0 4 8 (84289668374427) false = box12133_11_gram157_left := by decide +kernel

private def box12133_11_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram157_run0 0 0 4 8 (84289668374427) true).map Grid.toRows)
private def box12133_11_gram157_right : Option (Grid 12) := box12133_11_gram157_rightRows.map Grid.ofRows
private theorem box12133_11_gram157_right_eq : splitChild? row12133Orientation.signs box12133_11_gram157_run0 0 0 4 8 (84289668374427) true = box12133_11_gram157_right := by decide +kernel

private def box12133_11_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram157_left.bind (run row12133Orientation.signs 12 0xb5805183b04340315398938443b1b384b184b498b1984381))).map Grid.toRows)
private def box12133_11_gram158_run0 : Option (Grid 12) := box12133_11_gram158_run0Rows.map Grid.ofRows
private theorem box12133_11_gram158_run0_eq : (box12133_11_gram157_left.bind (run row12133Orientation.signs 12 0xb5805183b04340315398938443b1b384b184b498b1984381)) = box12133_11_gram158_run0 := by decide +kernel

private theorem box12133_11_gram158_run : box12133_11_gram157_left.bind (run row12133Orientation.signs 12 0xb5805183b04340315398938443b1b384b184b498b1984381) = box12133_11_gram158_run0 :=
  box12133_11_gram158_run0_eq

private def box12133_11_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram158_run0 0 0 1 10 (36916291881136) false).map Grid.toRows)
private def box12133_11_gram158_left : Option (Grid 12) := box12133_11_gram158_leftRows.map Grid.ofRows
private theorem box12133_11_gram158_left_eq : splitChild? row12133Orientation.signs box12133_11_gram158_run0 0 0 1 10 (36916291881136) false = box12133_11_gram158_left := by decide +kernel

private def box12133_11_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram158_run0 0 0 1 10 (36916291881136) true).map Grid.toRows)
private def box12133_11_gram158_right : Option (Grid 12) := box12133_11_gram158_rightRows.map Grid.ofRows
private theorem box12133_11_gram158_right_eq : splitChild? row12133Orientation.signs box12133_11_gram158_run0 0 0 1 10 (36916291881136) true = box12133_11_gram158_right := by decide +kernel

private def box12133_11_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram158_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_11_gram159_run0 : Option (Grid 12) := box12133_11_gram159_run0Rows.map Grid.ofRows
private theorem box12133_11_gram159_run0_eq : (box12133_11_gram158_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_11_gram159_run0 := by decide +kernel

private theorem box12133_11_gram159_run : box12133_11_gram158_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_11_gram159_run0 :=
  box12133_11_gram159_run0_eq

private def box12133_11_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram159_run0 0 0 1 8 (174734171815654) false).map Grid.toRows)
private def box12133_11_gram159_left : Option (Grid 12) := box12133_11_gram159_leftRows.map Grid.ofRows
private theorem box12133_11_gram159_left_eq : splitChild? row12133Orientation.signs box12133_11_gram159_run0 0 0 1 8 (174734171815654) false = box12133_11_gram159_left := by decide +kernel

private def box12133_11_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram159_run0 0 0 1 8 (174734171815654) true).map Grid.toRows)
private def box12133_11_gram159_right : Option (Grid 12) := box12133_11_gram159_rightRows.map Grid.ofRows
private theorem box12133_11_gram159_right_eq : splitChild? row12133Orientation.signs box12133_11_gram159_run0 0 0 1 8 (174734171815654) true = box12133_11_gram159_right := by decide +kernel

private def box12133_11_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram159_left.bind (run row12133Orientation.signs 26 0x60b2607272b1b2312130321021b772b6b7a6b07670b360b3b7a1ba71ba51ba41b731b231b58032404210b1989184b08440818031))).map Grid.toRows)
private def box12133_11_gram160_run0 : Option (Grid 12) := box12133_11_gram160_run0Rows.map Grid.ofRows
private theorem box12133_11_gram160_run0_eq : (box12133_11_gram159_left.bind (run row12133Orientation.signs 26 0x60b2607272b1b2312130321021b772b6b7a6b07670b360b3b7a1ba71ba51ba41b731b231b58032404210b1989184b08440818031)) = box12133_11_gram160_run0 := by decide +kernel

private theorem box12133_11_gram160_run : box12133_11_gram159_left.bind (run row12133Orientation.signs 26 0x60b2607272b1b2312130321021b772b6b7a6b07670b360b3b7a1ba71ba51ba41b731b231b58032404210b1989184b08440818031) = box12133_11_gram160_run0 :=
  box12133_11_gram160_run0_eq

def box12133_11_gram160 : Tree 12 := .close 26 0x60b2607272b1b2312130321021b772b6b7a6b07670b360b3b7a1ba71ba51ba41b731b231b58032404210b1989184b08440818031
private theorem box12133_11_gram160_checked : box12133_11_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram159_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram160_run (by decide +kernel)

private def box12133_11_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram159_right.bind (run row12133Orientation.signs 25 0xb0626032b2312130321021b332402140421042b332402130421042b332404031421043b14031b198b3849184438140818031))).map Grid.toRows)
private def box12133_11_gram161_run0 : Option (Grid 12) := box12133_11_gram161_run0Rows.map Grid.ofRows
private theorem box12133_11_gram161_run0_eq : (box12133_11_gram159_right.bind (run row12133Orientation.signs 25 0xb0626032b2312130321021b332402140421042b332402130421042b332404031421043b14031b198b3849184438140818031)) = box12133_11_gram161_run0 := by decide +kernel

private theorem box12133_11_gram161_run : box12133_11_gram159_right.bind (run row12133Orientation.signs 25 0xb0626032b2312130321021b332402140421042b332402130421042b332404031421043b14031b198b3849184438140818031) = box12133_11_gram161_run0 :=
  box12133_11_gram161_run0_eq

def box12133_11_gram161 : Tree 12 := .close 25 0xb0626032b2312130321021b332402140421042b332402130421042b332404031421043b14031b198b3849184438140818031
private theorem box12133_11_gram161_checked : box12133_11_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram159_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram161_run (by decide +kernel)

def box12133_11_gram159 : Tree 12 := .split 1 0x42a1 1 8 (174734171815654) box12133_11_gram160 box12133_11_gram161
private theorem box12133_11_gram159_checked : box12133_11_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram158_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram159_run box12133_11_gram159_left_eq box12133_11_gram159_right_eq box12133_11_gram160_checked box12133_11_gram161_checked

private def box12133_11_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram158_right.bind (run row12133Orientation.signs 19 0x54b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba8551a454b8ba84a841))).map Grid.toRows)
private def box12133_11_gram162_run0 : Option (Grid 12) := box12133_11_gram162_run0Rows.map Grid.ofRows
private theorem box12133_11_gram162_run0_eq : (box12133_11_gram158_right.bind (run row12133Orientation.signs 19 0x54b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba8551a454b8ba84a841)) = box12133_11_gram162_run0 := by decide +kernel

private theorem box12133_11_gram162_run : box12133_11_gram158_right.bind (run row12133Orientation.signs 19 0x54b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba8551a454b8ba84a841) = box12133_11_gram162_run0 :=
  box12133_11_gram162_run0_eq

private def box12133_11_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram162_run0 0 0 1 8 (174734171815654) false).map Grid.toRows)
private def box12133_11_gram162_left : Option (Grid 12) := box12133_11_gram162_leftRows.map Grid.ofRows
private theorem box12133_11_gram162_left_eq : splitChild? row12133Orientation.signs box12133_11_gram162_run0 0 0 1 8 (174734171815654) false = box12133_11_gram162_left := by decide +kernel

private def box12133_11_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram162_run0 0 0 1 8 (174734171815654) true).map Grid.toRows)
private def box12133_11_gram162_right : Option (Grid 12) := box12133_11_gram162_rightRows.map Grid.ofRows
private theorem box12133_11_gram162_right_eq : splitChild? row12133Orientation.signs box12133_11_gram162_run0 0 0 1 8 (174734171815654) true = box12133_11_gram162_right := by decide +kernel

private def box12133_11_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram162_left.bind (run row12133Orientation.signs 22 0x60b26072b2312130321021b772b6b7a6b07670b3b7a1b2a1a251ba41b731b198ba859184b0844081a8418031))).map Grid.toRows)
private def box12133_11_gram163_run0 : Option (Grid 12) := box12133_11_gram163_run0Rows.map Grid.ofRows
private theorem box12133_11_gram163_run0_eq : (box12133_11_gram162_left.bind (run row12133Orientation.signs 22 0x60b26072b2312130321021b772b6b7a6b07670b3b7a1b2a1a251ba41b731b198ba859184b0844081a8418031)) = box12133_11_gram163_run0 := by decide +kernel

private theorem box12133_11_gram163_run : box12133_11_gram162_left.bind (run row12133Orientation.signs 22 0x60b26072b2312130321021b772b6b7a6b07670b3b7a1b2a1a251ba41b731b198ba859184b0844081a8418031) = box12133_11_gram163_run0 :=
  box12133_11_gram163_run0_eq

def box12133_11_gram163 : Tree 12 := .close 22 0x60b26072b2312130321021b772b6b7a6b07670b3b7a1b2a1a251ba41b731b198ba859184b0844081a8418031
private theorem box12133_11_gram163_checked : box12133_11_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram162_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram163_run (by decide +kernel)

private def box12133_11_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram162_right.bind (run row12133Orientation.signs 27 0xb32121303210217551a451722130321054b821b772b6b7a6b7a1b5a175a1b2a1a251ba41b198a6b7ba8551a4ba8491845183b7a1a841))).map Grid.toRows)
private def box12133_11_gram164_run0 : Option (Grid 12) := box12133_11_gram164_run0Rows.map Grid.ofRows
private theorem box12133_11_gram164_run0_eq : (box12133_11_gram162_right.bind (run row12133Orientation.signs 27 0xb32121303210217551a451722130321054b821b772b6b7a6b7a1b5a175a1b2a1a251ba41b198a6b7ba8551a4ba8491845183b7a1a841)) = box12133_11_gram164_run0 := by decide +kernel

private theorem box12133_11_gram164_run : box12133_11_gram162_right.bind (run row12133Orientation.signs 27 0xb32121303210217551a451722130321054b821b772b6b7a6b7a1b5a175a1b2a1a251ba41b198a6b7ba8551a4ba8491845183b7a1a841) = box12133_11_gram164_run0 :=
  box12133_11_gram164_run0_eq

def box12133_11_gram164 : Tree 12 := .close 27 0xb32121303210217551a451722130321054b821b772b6b7a6b7a1b5a175a1b2a1a251ba41b198a6b7ba8551a4ba8491845183b7a1a841
private theorem box12133_11_gram164_checked : box12133_11_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram162_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram164_run (by decide +kernel)

def box12133_11_gram162 : Tree 12 := .split 19 0x54b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba8551a454b8ba84a841 1 8 (174734171815654) box12133_11_gram163 box12133_11_gram164
private theorem box12133_11_gram162_checked : box12133_11_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram158_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram162_run box12133_11_gram162_left_eq box12133_11_gram162_right_eq box12133_11_gram163_checked box12133_11_gram164_checked

def box12133_11_gram158 : Tree 12 := .split 12 0xb5805183b04340315398938443b1b384b184b498b1984381 1 10 (36916291881136) box12133_11_gram159 box12133_11_gram162
private theorem box12133_11_gram158_checked : box12133_11_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram157_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram158_run box12133_11_gram158_left_eq box12133_11_gram158_right_eq box12133_11_gram159_checked box12133_11_gram162_checked

private def box12133_11_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram157_right.bind (run row12133Orientation.signs 32 0xa6b7b043b7a1ba5187b4b384518343b1b7a1ba515398b3849384518343b15398b38443b1b5a1b3849384518343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081))).map Grid.toRows)
private def box12133_11_gram165_run0 : Option (Grid 12) := box12133_11_gram165_run0Rows.map Grid.ofRows
private theorem box12133_11_gram165_run0_eq : (box12133_11_gram157_right.bind (run row12133Orientation.signs 32 0xa6b7b043b7a1ba5187b4b384518343b1b7a1ba515398b3849384518343b15398b38443b1b5a1b3849384518343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081)) = box12133_11_gram165_run0 := by decide +kernel

private def box12133_11_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram165_run0.bind (run row12133Orientation.signs 6 0xa6b7b043b7a1ba5187b4b384))).map Grid.toRows)
private def box12133_11_gram165_run32 : Option (Grid 12) := box12133_11_gram165_run32Rows.map Grid.ofRows
private theorem box12133_11_gram165_run32_eq : (box12133_11_gram165_run0.bind (run row12133Orientation.signs 6 0xa6b7b043b7a1ba5187b4b384)) = box12133_11_gram165_run32 := by decide +kernel

private theorem box12133_11_gram165_run : box12133_11_gram157_right.bind (run row12133Orientation.signs 38 0xa6b7b043b7a1ba5187b4b384518343b1b7a1ba515398b3849384518343b15398b38443b1b5a1b3849384518343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081) = box12133_11_gram165_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xa6b7b043b7a1ba5187b4b384518343b1b7a1ba515398b3849384518343b15398b38443b1b5a1b3849384518343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081 box12133_11_gram165_run0_eq (box12133_11_gram165_run32_eq)

private def box12133_11_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram165_run32 0 0 1 10 (36916291881136) false).map Grid.toRows)
private def box12133_11_gram165_left : Option (Grid 12) := box12133_11_gram165_leftRows.map Grid.ofRows
private theorem box12133_11_gram165_left_eq : splitChild? row12133Orientation.signs box12133_11_gram165_run32 0 0 1 10 (36916291881136) false = box12133_11_gram165_left := by decide +kernel

private def box12133_11_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram165_run32 0 0 1 10 (36916291881136) true).map Grid.toRows)
private def box12133_11_gram165_right : Option (Grid 12) := box12133_11_gram165_rightRows.map Grid.ofRows
private theorem box12133_11_gram165_right_eq : splitChild? row12133Orientation.signs box12133_11_gram165_run32 0 0 1 10 (36916291881136) true = box12133_11_gram165_right := by decide +kernel

private def box12133_11_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram165_left.bind (run row12133Orientation.signs 19 0x40b8b0766072b7a172b6ba85b7a1a871b27172b6ba857083b7a187a1b5a1b2a1a871ba51a841))).map Grid.toRows)
private def box12133_11_gram166_run0 : Option (Grid 12) := box12133_11_gram166_run0Rows.map Grid.ofRows
private theorem box12133_11_gram166_run0_eq : (box12133_11_gram165_left.bind (run row12133Orientation.signs 19 0x40b8b0766072b7a172b6ba85b7a1a871b27172b6ba857083b7a187a1b5a1b2a1a871ba51a841)) = box12133_11_gram166_run0 := by decide +kernel

private theorem box12133_11_gram166_run : box12133_11_gram165_left.bind (run row12133Orientation.signs 19 0x40b8b0766072b7a172b6ba85b7a1a871b27172b6ba857083b7a187a1b5a1b2a1a871ba51a841) = box12133_11_gram166_run0 :=
  box12133_11_gram166_run0_eq

def box12133_11_gram166 : Tree 12 := .close 19 0x40b8b0766072b7a172b6ba85b7a1a871b27172b6ba857083b7a187a1b5a1b2a1a871ba51a841
private theorem box12133_11_gram166_checked : box12133_11_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram165_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram166_run (by decide +kernel)

private def box12133_11_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram165_right.bind (run row12133Orientation.signs 32 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b2712130321021b772b6b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841))).map Grid.toRows)
private def box12133_11_gram167_run0 : Option (Grid 12) := box12133_11_gram167_run0Rows.map Grid.ofRows
private theorem box12133_11_gram167_run0_eq : (box12133_11_gram165_right.bind (run row12133Orientation.signs 32 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b2712130321021b772b6b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841)) = box12133_11_gram167_run0 := by decide +kernel

private def box12133_11_gram167_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram167_run0.bind (run row12133Orientation.signs 30 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b271))).map Grid.toRows)
private def box12133_11_gram167_run32 : Option (Grid 12) := box12133_11_gram167_run32Rows.map Grid.ofRows
private theorem box12133_11_gram167_run32_eq : (box12133_11_gram167_run0.bind (run row12133Orientation.signs 30 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b271)) = box12133_11_gram167_run32 := by decide +kernel

private theorem box12133_11_gram167_run : box12133_11_gram165_right.bind (run row12133Orientation.signs 62 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b2712130321021b772b6b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841) = box12133_11_gram167_run32 :=
  run_from_eq row12133Orientation.signs 32 30 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b2712130321021b772b6b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841 box12133_11_gram167_run0_eq (box12133_11_gram167_run32_eq)

def box12133_11_gram167 : Tree 12 := .close 62 0xb08440b3b06243b140b1b23132402140b130213043104210321040b8b08442b340b36072b062b2712130321072b66072b2712130321021b772b6b2712130321021b772b6b2712130321021b772b6b27172b6b7a6b271a6b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841
private theorem box12133_11_gram167_checked : box12133_11_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram165_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram167_run (by decide +kernel)

def box12133_11_gram165 : Tree 12 := .split 38 0xa6b7b043b7a1ba5187b4b384518343b1b7a1ba515398b3849384518343b15398b38443b1b5a1b3849384518343b1b38474b143b1ba71ba41b731b4985398b198ba84b3849384918443814081 1 10 (36916291881136) box12133_11_gram166 box12133_11_gram167
private theorem box12133_11_gram165_checked : box12133_11_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram157_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram165_run box12133_11_gram165_left_eq box12133_11_gram165_right_eq box12133_11_gram166_checked box12133_11_gram167_checked

def box12133_11_gram157 : Tree 12 := .split 1 0x8031 4 8 (84289668374427) box12133_11_gram158 box12133_11_gram165
private theorem box12133_11_gram157_checked : box12133_11_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram156_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram157_run box12133_11_gram157_left_eq box12133_11_gram157_right_eq box12133_11_gram158_checked box12133_11_gram165_checked

private def box12133_11_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram156_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031))).map Grid.toRows)
private def box12133_11_gram168_run0 : Option (Grid 12) := box12133_11_gram168_run0Rows.map Grid.ofRows
private theorem box12133_11_gram168_run0_eq : (box12133_11_gram156_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031)) = box12133_11_gram168_run0 := by decide +kernel

private theorem box12133_11_gram168_run : box12133_11_gram156_right.bind (run row12133Orientation.signs 6 0x904140319184438140818031) = box12133_11_gram168_run0 :=
  box12133_11_gram168_run0_eq

private def box12133_11_gram168_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram168_run0 0 0 4 8 (84289668374427) false).map Grid.toRows)
private def box12133_11_gram168_left : Option (Grid 12) := box12133_11_gram168_leftRows.map Grid.ofRows
private theorem box12133_11_gram168_left_eq : splitChild? row12133Orientation.signs box12133_11_gram168_run0 0 0 4 8 (84289668374427) false = box12133_11_gram168_left := by decide +kernel

private def box12133_11_gram168_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram168_run0 0 0 4 8 (84289668374427) true).map Grid.toRows)
private def box12133_11_gram168_right : Option (Grid 12) := box12133_11_gram168_rightRows.map Grid.ofRows
private theorem box12133_11_gram168_right_eq : splitChild? row12133Orientation.signs box12133_11_gram168_run0 0 0 4 8 (84289668374427) true = box12133_11_gram168_right := by decide +kernel

private def box12133_11_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram168_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021402130321042b321b3b0434031324021304210b38442b3408343b1b2318031403132404210b1984083814343b180314031b38443b1b498b198b38491848143))).map Grid.toRows)
private def box12133_11_gram169_run0 : Option (Grid 12) := box12133_11_gram169_run0Rows.map Grid.ofRows
private theorem box12133_11_gram169_run0_eq : (box12133_11_gram168_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321021402130321042b321b3b0434031324021304210b38442b3408343b1b2318031403132404210b1984083814343b180314031b38443b1b498b198b38491848143)) = box12133_11_gram169_run0 := by decide +kernel

private def box12133_11_gram169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram169_run0.bind (run row12133Orientation.signs 5 0xb0626032b23121303210))).map Grid.toRows)
private def box12133_11_gram169_run32 : Option (Grid 12) := box12133_11_gram169_run32Rows.map Grid.ofRows
private theorem box12133_11_gram169_run32_eq : (box12133_11_gram169_run0.bind (run row12133Orientation.signs 5 0xb0626032b23121303210)) = box12133_11_gram169_run32 := by decide +kernel

private theorem box12133_11_gram169_run : box12133_11_gram168_left.bind (run row12133Orientation.signs 37 0xb0626032b2312130321021402130321042b321b3b0434031324021304210b38442b3408343b1b2318031403132404210b1984083814343b180314031b38443b1b498b198b38491848143) = box12133_11_gram169_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb0626032b2312130321021402130321042b321b3b0434031324021304210b38442b3408343b1b2318031403132404210b1984083814343b180314031b38443b1b498b198b38491848143 box12133_11_gram169_run0_eq (box12133_11_gram169_run32_eq)

def box12133_11_gram169 : Tree 12 := .close 37 0xb0626032b2312130321021402130321042b321b3b0434031324021304210b38442b3408343b1b2318031403132404210b1984083814343b180314031b38443b1b498b198b38491848143
private theorem box12133_11_gram169_checked : box12133_11_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram168_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram169_run (by decide +kernel)

private def box12133_11_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram168_right.bind (run row12133Orientation.signs 8 0x403143b1b38443b1b498b198b3849184))).map Grid.toRows)
private def box12133_11_gram170_run0 : Option (Grid 12) := box12133_11_gram170_run0Rows.map Grid.ofRows
private theorem box12133_11_gram170_run0_eq : (box12133_11_gram168_right.bind (run row12133Orientation.signs 8 0x403143b1b38443b1b498b198b3849184)) = box12133_11_gram170_run0 := by decide +kernel

private theorem box12133_11_gram170_run : box12133_11_gram168_right.bind (run row12133Orientation.signs 8 0x403143b1b38443b1b498b198b3849184) = box12133_11_gram170_run0 :=
  box12133_11_gram170_run0_eq

private def box12133_11_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram170_run0 0 0 1 10 (36916291881136) false).map Grid.toRows)
private def box12133_11_gram170_left : Option (Grid 12) := box12133_11_gram170_leftRows.map Grid.ofRows
private theorem box12133_11_gram170_left_eq : splitChild? row12133Orientation.signs box12133_11_gram170_run0 0 0 1 10 (36916291881136) false = box12133_11_gram170_left := by decide +kernel

private def box12133_11_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram170_run0 0 0 1 10 (36916291881136) true).map Grid.toRows)
private def box12133_11_gram170_right : Option (Grid 12) := box12133_11_gram170_rightRows.map Grid.ofRows
private theorem box12133_11_gram170_right_eq : splitChild? row12133Orientation.signs box12133_11_gram170_run0 0 0 1 10 (36916291881136) true = box12133_11_gram170_right := by decide +kernel

private def box12133_11_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram170_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_11_gram171_run0 : Option (Grid 12) := box12133_11_gram171_run0Rows.map Grid.ofRows
private theorem box12133_11_gram171_run0_eq : (box12133_11_gram170_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_11_gram171_run0 := by decide +kernel

private theorem box12133_11_gram171_run : box12133_11_gram170_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_11_gram171_run0 :=
  box12133_11_gram171_run0_eq

private def box12133_11_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram171_run0 0 0 1 8 (197058799953022) false).map Grid.toRows)
private def box12133_11_gram171_left : Option (Grid 12) := box12133_11_gram171_leftRows.map Grid.ofRows
private theorem box12133_11_gram171_left_eq : splitChild? row12133Orientation.signs box12133_11_gram171_run0 0 0 1 8 (197058799953022) false = box12133_11_gram171_left := by decide +kernel

private def box12133_11_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram171_run0 0 0 1 8 (197058799953022) true).map Grid.toRows)
private def box12133_11_gram171_right : Option (Grid 12) := box12133_11_gram171_rightRows.map Grid.ofRows
private theorem box12133_11_gram171_right_eq : splitChild? row12133Orientation.signs box12133_11_gram171_run0 0 0 1 8 (197058799953022) true = box12133_11_gram171_right := by decide +kernel

private def box12133_11_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram171_left.bind (run row12133Orientation.signs 32 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183a07332402130421032954031213053983295a3b4b384938470b343b1b7a1ba41a341b5809580538092805398b1985098b384938491849084b043438140818031))).map Grid.toRows)
private def box12133_11_gram172_run0 : Option (Grid 12) := box12133_11_gram172_run0Rows.map Grid.ofRows
private theorem box12133_11_gram172_run0_eq : (box12133_11_gram171_left.bind (run row12133Orientation.signs 32 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183a07332402130421032954031213053983295a3b4b384938470b343b1b7a1ba41a341b5809580538092805398b1985098b384938491849084b043438140818031)) = box12133_11_gram172_run0 := by decide +kernel

private def box12133_11_gram172_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram172_run0.bind (run row12133Orientation.signs 26 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183))).map Grid.toRows)
private def box12133_11_gram172_run32 : Option (Grid 12) := box12133_11_gram172_run32Rows.map Grid.ofRows
private theorem box12133_11_gram172_run32_eq : (box12133_11_gram172_run0.bind (run row12133Orientation.signs 26 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183)) = box12133_11_gram172_run32 := by decide +kernel

private theorem box12133_11_gram172_run : box12133_11_gram171_left.bind (run row12133Orientation.signs 58 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183a07332402130421032954031213053983295a3b4b384938470b343b1b7a1ba41a341b5809580538092805398b1985098b384938491849084b043438140818031) = box12133_11_gram172_run32 :=
  run_from_eq row12133Orientation.signs 32 26 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183a07332402130421032954031213053983295a3b4b384938470b343b1b7a1ba41a341b5809580538092805398b1985098b384938491849084b043438140818031 box12133_11_gram172_run0_eq (box12133_11_gram172_run32_eq)

def box12133_11_gram172 : Tree 12 := .close 58 0xb062b23121303210b043607270a12140213072b6b38442b3a073a3b143b1b7a170a1ba51a041b231324021304210b59842b35183a07332402130421032954031213053983295a3b4b384938470b343b1b7a1ba41a341b5809580538092805398b1985098b384938491849084b043438140818031
private theorem box12133_11_gram172_checked : box12133_11_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram171_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram172_run (by decide +kernel)

private def box12133_11_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram171_right.bind (run row12133Orientation.signs 29 0xb08440b3b0626032b2312130321021b332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031))).map Grid.toRows)
private def box12133_11_gram173_run0 : Option (Grid 12) := box12133_11_gram173_run0Rows.map Grid.ofRows
private theorem box12133_11_gram173_run0_eq : (box12133_11_gram171_right.bind (run row12133Orientation.signs 29 0xb08440b3b0626032b2312130321021b332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031)) = box12133_11_gram173_run0 := by decide +kernel

private theorem box12133_11_gram173_run : box12133_11_gram171_right.bind (run row12133Orientation.signs 29 0xb08440b3b0626032b2312130321021b332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031) = box12133_11_gram173_run0 :=
  box12133_11_gram173_run0_eq

def box12133_11_gram173 : Tree 12 := .close 29 0xb08440b3b0626032b2312130321021b332402130421042b34031324021304210b38442b343b1215032404210b198519850989184908440838031
private theorem box12133_11_gram173_checked : box12133_11_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram171_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram173_run (by decide +kernel)

def box12133_11_gram171 : Tree 12 := .split 1 0x42a1 1 8 (197058799953022) box12133_11_gram172 box12133_11_gram173
private theorem box12133_11_gram171_checked : box12133_11_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram170_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram171_run box12133_11_gram171_left_eq box12133_11_gram171_right_eq box12133_11_gram172_checked box12133_11_gram173_checked

private def box12133_11_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram170_right.bind (run row12133Orientation.signs 32 0x3295ba85a8b4938443b1928054b85398ba85a8b4b1a4b3849384908443b14031ba85a8b4b1a4b384ba85a8b443b1ba85a8b4b1a4b384ba85a8b4ba85b580b043ba84a841))).map Grid.toRows)
private def box12133_11_gram174_run0 : Option (Grid 12) := box12133_11_gram174_run0Rows.map Grid.ofRows
private theorem box12133_11_gram174_run0_eq : (box12133_11_gram170_right.bind (run row12133Orientation.signs 32 0x3295ba85a8b4938443b1928054b85398ba85a8b4b1a4b3849384908443b14031ba85a8b4b1a4b384ba85a8b443b1ba85a8b4b1a4b384ba85a8b4ba85b580b043ba84a841)) = box12133_11_gram174_run0 := by decide +kernel

private def box12133_11_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram174_run0.bind (run row12133Orientation.signs 2 0x3295ba85))).map Grid.toRows)
private def box12133_11_gram174_run32 : Option (Grid 12) := box12133_11_gram174_run32Rows.map Grid.ofRows
private theorem box12133_11_gram174_run32_eq : (box12133_11_gram174_run0.bind (run row12133Orientation.signs 2 0x3295ba85)) = box12133_11_gram174_run32 := by decide +kernel

private theorem box12133_11_gram174_run : box12133_11_gram170_right.bind (run row12133Orientation.signs 34 0x3295ba85a8b4938443b1928054b85398ba85a8b4b1a4b3849384908443b14031ba85a8b4b1a4b384ba85a8b443b1ba85a8b4b1a4b384ba85a8b4ba85b580b043ba84a841) = box12133_11_gram174_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x3295ba85a8b4938443b1928054b85398ba85a8b4b1a4b3849384908443b14031ba85a8b4b1a4b384ba85a8b443b1ba85a8b4b1a4b384ba85a8b4ba85b580b043ba84a841 box12133_11_gram174_run0_eq (box12133_11_gram174_run32_eq)

private def box12133_11_gram174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram174_run32 0 0 1 8 (197058799953022) false).map Grid.toRows)
private def box12133_11_gram174_left : Option (Grid 12) := box12133_11_gram174_leftRows.map Grid.ofRows
private theorem box12133_11_gram174_left_eq : splitChild? row12133Orientation.signs box12133_11_gram174_run32 0 0 1 8 (197058799953022) false = box12133_11_gram174_left := by decide +kernel

private def box12133_11_gram174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram174_run32 0 0 1 8 (197058799953022) true).map Grid.toRows)
private def box12133_11_gram174_right : Option (Grid 12) := box12133_11_gram174_rightRows.map Grid.ofRows
private theorem box12133_11_gram174_right_eq : splitChild? row12133Orientation.signs box12133_11_gram174_run32 0 0 1 8 (197058799953022) true = box12133_11_gram174_right := by decide +kernel

private def box12133_11_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram174_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b0626032b23140312130321021b772b6b7a663b443b1b7a1b271213064baa6b772b6b7a63295ba85a8b4b384938443b1b7a1b2a1ba41b198a6b7ba859184b7a1a8418031))).map Grid.toRows)
private def box12133_11_gram175_run0 : Option (Grid 12) := box12133_11_gram175_run0Rows.map Grid.ofRows
private theorem box12133_11_gram175_run0_eq : (box12133_11_gram174_left.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b0626032b23140312130321021b772b6b7a663b443b1b7a1b271213064baa6b772b6b7a63295ba85a8b4b384938443b1b7a1b2a1ba41b198a6b7ba859184b7a1a8418031)) = box12133_11_gram175_run0 := by decide +kernel

private def box12133_11_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram175_run0.bind (run row12133Orientation.signs 6 0x40b880b4b08440b3b0626032))).map Grid.toRows)
private def box12133_11_gram175_run32 : Option (Grid 12) := box12133_11_gram175_run32Rows.map Grid.ofRows
private theorem box12133_11_gram175_run32_eq : (box12133_11_gram175_run0.bind (run row12133Orientation.signs 6 0x40b880b4b08440b3b0626032)) = box12133_11_gram175_run32 := by decide +kernel

private theorem box12133_11_gram175_run : box12133_11_gram174_left.bind (run row12133Orientation.signs 38 0x40b880b4b08440b3b0626032b23140312130321021b772b6b7a663b443b1b7a1b271213064baa6b772b6b7a63295ba85a8b4b384938443b1b7a1b2a1ba41b198a6b7ba859184b7a1a8418031) = box12133_11_gram175_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0x40b880b4b08440b3b0626032b23140312130321021b772b6b7a663b443b1b7a1b271213064baa6b772b6b7a63295ba85a8b4b384938443b1b7a1b2a1ba41b198a6b7ba859184b7a1a8418031 box12133_11_gram175_run0_eq (box12133_11_gram175_run32_eq)

def box12133_11_gram175 : Tree 12 := .close 38 0x40b880b4b08440b3b0626032b23140312130321021b772b6b7a663b443b1b7a1b271213064baa6b772b6b7a63295ba85a8b4b384938443b1b7a1b2a1ba41b198a6b7ba859184b7a1a8418031
private theorem box12133_11_gram175_checked : box12133_11_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram174_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram175_run (by decide +kernel)

private def box12133_11_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram174_right.bind (run row12133Orientation.signs 32 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b38442b3b05243b1b7a1b5a142a1a951ba41a941a041b231215032404210b19851985098a6b7ba85b1a451a4ba84b384918490844083b7a142a1a841803140312130))).map Grid.toRows)
private def box12133_11_gram176_run0 : Option (Grid 12) := box12133_11_gram176_run0Rows.map Grid.ofRows
private theorem box12133_11_gram176_run0_eq : (box12133_11_gram174_right.bind (run row12133Orientation.signs 32 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b38442b3b05243b1b7a1b5a142a1a951ba41a941a041b231215032404210b19851985098a6b7ba85b1a451a4ba84b384918490844083b7a142a1a841803140312130)) = box12133_11_gram176_run0 := by decide +kernel

private def box12133_11_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram176_run0.bind (run row12133Orientation.signs 17 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b384))).map Grid.toRows)
private def box12133_11_gram176_run32 : Option (Grid 12) := box12133_11_gram176_run32Rows.map Grid.ofRows
private theorem box12133_11_gram176_run32_eq : (box12133_11_gram176_run0.bind (run row12133Orientation.signs 17 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b384)) = box12133_11_gram176_run32 := by decide +kernel

private theorem box12133_11_gram176_run : box12133_11_gram174_right.bind (run row12133Orientation.signs 49 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b38442b3b05243b1b7a1b5a142a1a951ba41a941a041b231215032404210b19851985098a6b7ba85b1a451a4ba84b384918490844083b7a142a1a841803140312130) = box12133_11_gram176_run32 :=
  run_from_eq row12133Orientation.signs 32 17 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b38442b3b05243b1b7a1b5a142a1a951ba41a941a041b231215032404210b19851985098a6b7ba85b1a451a4ba84b384918490844083b7a142a1a841803140312130 box12133_11_gram176_run0_eq (box12133_11_gram176_run32_eq)

def box12133_11_gram176 : Tree 12 := .close 49 0x40b8b043b062b231403132402130321060a9a6b721b772b6b7a69085a0b4b1a4b38442b3b05243b1b7a1b5a142a1a951ba41a941a041b231215032404210b19851985098a6b7ba85b1a451a4ba84b384918490844083b7a142a1a841803140312130
private theorem box12133_11_gram176_checked : box12133_11_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram174_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram176_run (by decide +kernel)

def box12133_11_gram174 : Tree 12 := .split 34 0x3295ba85a8b4938443b1928054b85398ba85a8b4b1a4b3849384908443b14031ba85a8b4b1a4b384ba85a8b443b1ba85a8b4b1a4b384ba85a8b4ba85b580b043ba84a841 1 8 (197058799953022) box12133_11_gram175 box12133_11_gram176
private theorem box12133_11_gram174_checked : box12133_11_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram170_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram174_run box12133_11_gram174_left_eq box12133_11_gram174_right_eq box12133_11_gram175_checked box12133_11_gram176_checked

def box12133_11_gram170 : Tree 12 := .split 8 0x403143b1b38443b1b498b198b3849184 1 10 (36916291881136) box12133_11_gram171 box12133_11_gram174
private theorem box12133_11_gram170_checked : box12133_11_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram168_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram170_run box12133_11_gram170_left_eq box12133_11_gram170_right_eq box12133_11_gram171_checked box12133_11_gram174_checked

def box12133_11_gram168 : Tree 12 := .split 6 0x904140319184438140818031 4 8 (84289668374427) box12133_11_gram169 box12133_11_gram170
private theorem box12133_11_gram168_checked : box12133_11_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram156_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram168_run box12133_11_gram168_left_eq box12133_11_gram168_right_eq box12133_11_gram169_checked box12133_11_gram170_checked

def box12133_11_gram156 : Tree 12 := .split 2 0x74a142a1 1 8 (185896485884338) box12133_11_gram157 box12133_11_gram168
private theorem box12133_11_gram156_checked : box12133_11_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram155_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram156_run box12133_11_gram156_left_eq box12133_11_gram156_right_eq box12133_11_gram157_checked box12133_11_gram168_checked

private theorem box12133_11_gram177_run : box12133_11_gram155_right.bind (run row12133Orientation.signs 0 0x0) = box12133_11_gram155_right :=
  run_from_zero row12133Orientation.signs 0 box12133_11_gram155_right

private def box12133_11_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram155_right 0 0 1 8 (185896485884338) false).map Grid.toRows)
private def box12133_11_gram177_left : Option (Grid 12) := box12133_11_gram177_leftRows.map Grid.ofRows
private theorem box12133_11_gram177_left_eq : splitChild? row12133Orientation.signs box12133_11_gram155_right 0 0 1 8 (185896485884338) false = box12133_11_gram177_left := by decide +kernel

private def box12133_11_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram155_right 0 0 1 8 (185896485884338) true).map Grid.toRows)
private def box12133_11_gram177_right : Option (Grid 12) := box12133_11_gram177_rightRows.map Grid.ofRows
private theorem box12133_11_gram177_right_eq : splitChild? row12133Orientation.signs box12133_11_gram155_right 0 0 1 8 (185896485884338) true = box12133_11_gram177_right := by decide +kernel

private def box12133_11_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram177_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_11_gram178_run0 : Option (Grid 12) := box12133_11_gram178_run0Rows.map Grid.ofRows
private theorem box12133_11_gram178_run0_eq : (box12133_11_gram177_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_11_gram178_run0 := by decide +kernel

private theorem box12133_11_gram178_run : box12133_11_gram177_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_11_gram178_run0 :=
  box12133_11_gram178_run0_eq

private def box12133_11_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram178_run0 0 0 4 8 (84289668374427) false).map Grid.toRows)
private def box12133_11_gram178_left : Option (Grid 12) := box12133_11_gram178_leftRows.map Grid.ofRows
private theorem box12133_11_gram178_left_eq : splitChild? row12133Orientation.signs box12133_11_gram178_run0 0 0 4 8 (84289668374427) false = box12133_11_gram178_left := by decide +kernel

private def box12133_11_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram178_run0 0 0 4 8 (84289668374427) true).map Grid.toRows)
private def box12133_11_gram178_right : Option (Grid 12) := box12133_11_gram178_rightRows.map Grid.ofRows
private theorem box12133_11_gram178_right_eq : splitChild? row12133Orientation.signs box12133_11_gram178_run0 0 0 4 8 (84289668374427) true = box12133_11_gram178_right := by decide +kernel

private def box12133_11_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram178_left.bind (run row12133Orientation.signs 32 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a25154b851a45183b5a1b2a154b85398ba8551a4938443b1b5a154b8ba8551a4b384b1845183ba41b58054b8b4985398b198ba849384b1849184b08443814081a841))).map Grid.toRows)
private def box12133_11_gram179_run0 : Option (Grid 12) := box12133_11_gram179_run0Rows.map Grid.ofRows
private theorem box12133_11_gram179_run0_eq : (box12133_11_gram178_left.bind (run row12133Orientation.signs 32 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a25154b851a45183b5a1b2a154b85398ba8551a4938443b1b5a154b8ba8551a4b384b1845183ba41b58054b8b4985398b198ba849384b1849184b08443814081a841)) = box12133_11_gram179_run0 := by decide +kernel

private def box12133_11_gram179_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram179_run0.bind (run row12133Orientation.signs 15 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a251))).map Grid.toRows)
private def box12133_11_gram179_run32 : Option (Grid 12) := box12133_11_gram179_run32Rows.map Grid.ofRows
private theorem box12133_11_gram179_run32_eq : (box12133_11_gram179_run0.bind (run row12133Orientation.signs 15 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a251)) = box12133_11_gram179_run32 := by decide +kernel

private theorem box12133_11_gram179_run : box12133_11_gram178_left.bind (run row12133Orientation.signs 47 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a25154b851a45183b5a1b2a154b85398ba8551a4938443b1b5a154b8ba8551a4b384b1845183ba41b58054b8b4985398b198ba849384b1849184b08443814081a841) = box12133_11_gram179_run32 :=
  run_from_eq row12133Orientation.signs 32 15 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a25154b851a45183b5a1b2a154b85398ba8551a4938443b1b5a154b8ba8551a4b384b1845183ba41b58054b8b4985398b198ba849384b1849184b08443814081a841 box12133_11_gram179_run0_eq (box12133_11_gram179_run32_eq)

def box12133_11_gram179 : Tree 12 := .close 47 0xa2b1b2a1ba51a251ba412130321021baba85a8b4b1a451a4b5a1ba51a25154b851a45183b5a1b2a154b85398ba8551a4938443b1b5a154b8ba8551a4b384b1845183ba41b58054b8b4985398b198ba849384b1849184b08443814081a841
private theorem box12133_11_gram179_checked : box12133_11_gram179.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram178_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram179_run (by decide +kernel)

private def box12133_11_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram178_right.bind (run row12133Orientation.signs 32 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b85398b5a1ba51a6b751a49384518343b154b85398b384938443b1b5a1b7a6ba85b38490845183ba419031b580b4985398b198ba8493849184b08443814081a841))).map Grid.toRows)
private def box12133_11_gram180_run0 : Option (Grid 12) := box12133_11_gram180_run0Rows.map Grid.ofRows
private theorem box12133_11_gram180_run0_eq : (box12133_11_gram178_right.bind (run row12133Orientation.signs 32 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b85398b5a1ba51a6b751a49384518343b154b85398b384938443b1b5a1b7a6ba85b38490845183ba419031b580b4985398b198ba8493849184b08443814081a841)) = box12133_11_gram180_run0 := by decide +kernel

private def box12133_11_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram180_run0.bind (run row12133Orientation.signs 29 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b8))).map Grid.toRows)
private def box12133_11_gram180_run32 : Option (Grid 12) := box12133_11_gram180_run32Rows.map Grid.ofRows
private theorem box12133_11_gram180_run32_eq : (box12133_11_gram180_run0.bind (run row12133Orientation.signs 29 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b8)) = box12133_11_gram180_run32 := by decide +kernel

private theorem box12133_11_gram180_run : box12133_11_gram178_right.bind (run row12133Orientation.signs 61 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b85398b5a1ba51a6b751a49384518343b154b85398b384938443b1b5a1b7a6ba85b38490845183ba419031b580b4985398b198ba8493849184b08443814081a841) = box12133_11_gram180_run32 :=
  run_from_eq row12133Orientation.signs 32 29 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b85398b5a1ba51a6b751a49384518343b154b85398b384938443b1b5a1b7a6ba85b38490845183ba419031b580b4985398b198ba8493849184b08443814081a841 box12133_11_gram180_run0_eq (box12133_11_gram180_run32_eq)

def box12133_11_gram180 : Tree 12 := .close 61 0x32b12130321021b772b6b7a6b1a4b7a1b2a1ba51a251ba4121303210a6b721b772b6b7a6b1a45183b7a1b2a1ba51a2515310509851a4518354b85398b5a1ba51a6b751a49384518343b154b85398b384938443b1b5a1b7a6ba85b38490845183ba419031b580b4985398b198ba8493849184b08443814081a841
private theorem box12133_11_gram180_checked : box12133_11_gram180.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram178_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram180_run (by decide +kernel)

def box12133_11_gram178 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (84289668374427) box12133_11_gram179 box12133_11_gram180
private theorem box12133_11_gram178_checked : box12133_11_gram178.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram177_left = true :=
  Tree.checkToFrom_split_eq box12133_11_gram178_run box12133_11_gram178_left_eq box12133_11_gram178_right_eq box12133_11_gram179_checked box12133_11_gram180_checked

private def box12133_11_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram177_right.bind (run row12133Orientation.signs 17 0x51a454b8b580b04343b14031b38443b1b38443b1b38443b1b1989184408343818031))).map Grid.toRows)
private def box12133_11_gram181_run0 : Option (Grid 12) := box12133_11_gram181_run0Rows.map Grid.ofRows
private theorem box12133_11_gram181_run0_eq : (box12133_11_gram177_right.bind (run row12133Orientation.signs 17 0x51a454b8b580b04343b14031b38443b1b38443b1b38443b1b1989184408343818031)) = box12133_11_gram181_run0 := by decide +kernel

private theorem box12133_11_gram181_run : box12133_11_gram177_right.bind (run row12133Orientation.signs 17 0x51a454b8b580b04343b14031b38443b1b38443b1b38443b1b1989184408343818031) = box12133_11_gram181_run0 :=
  box12133_11_gram181_run0_eq

private def box12133_11_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram181_run0 0 0 4 8 (84289668374427) false).map Grid.toRows)
private def box12133_11_gram181_left : Option (Grid 12) := box12133_11_gram181_leftRows.map Grid.ofRows
private theorem box12133_11_gram181_left_eq : splitChild? row12133Orientation.signs box12133_11_gram181_run0 0 0 4 8 (84289668374427) false = box12133_11_gram181_left := by decide +kernel

private def box12133_11_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_11_gram181_run0 0 0 4 8 (84289668374427) true).map Grid.toRows)
private def box12133_11_gram181_right : Option (Grid 12) := box12133_11_gram181_rightRows.map Grid.ofRows
private theorem box12133_11_gram181_right_eq : splitChild? row12133Orientation.signs box12133_11_gram181_run0 0 0 4 8 (84289668374427) true = box12133_11_gram181_right := by decide +kernel

private def box12133_11_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram181_left.bind (run row12133Orientation.signs 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498))).map Grid.toRows)
private def box12133_11_gram182_run0 : Option (Grid 12) := box12133_11_gram182_run0Rows.map Grid.ofRows
private theorem box12133_11_gram182_run0_eq : (box12133_11_gram181_left.bind (run row12133Orientation.signs 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498)) = box12133_11_gram182_run0 := by decide +kernel

private theorem box12133_11_gram182_run : box12133_11_gram181_left.bind (run row12133Orientation.signs 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498) = box12133_11_gram182_run0 :=
  box12133_11_gram182_run0_eq

def box12133_11_gram182 : Tree 12 := .close 14 0x108551a454b8b5a1ba41b1985198ba8551a4ba848143a84154b8b498
private theorem box12133_11_gram182_checked : box12133_11_gram182.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram181_left = true :=
  Tree.checkToFrom_close_eq box12133_11_gram182_run (by decide +kernel)

private def box12133_11_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram181_right.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a4ba84b384938443b1b580b498b1985198ba859184b084a841))).map Grid.toRows)
private def box12133_11_gram183_run0 : Option (Grid 12) := box12133_11_gram183_run0Rows.map Grid.ofRows
private theorem box12133_11_gram183_run0_eq : (box12133_11_gram181_right.bind (run row12133Orientation.signs 32 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a4ba84b384938443b1b580b498b1985198ba859184b084a841)) = box12133_11_gram183_run0 := by decide +kernel

private def box12133_11_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_11_gram183_run0.bind (run row12133Orientation.signs 28 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a493845183))).map Grid.toRows)
private def box12133_11_gram183_run32 : Option (Grid 12) := box12133_11_gram183_run32Rows.map Grid.ofRows
private theorem box12133_11_gram183_run32_eq : (box12133_11_gram183_run0.bind (run row12133Orientation.signs 28 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a493845183)) = box12133_11_gram183_run32 := by decide +kernel

private theorem box12133_11_gram183_run : box12133_11_gram181_right.bind (run row12133Orientation.signs 60 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a4ba84b384938443b1b580b498b1985198ba859184b084a841) = box12133_11_gram183_run32 :=
  run_from_eq row12133Orientation.signs 32 28 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a4ba84b384938443b1b580b498b1985198ba859184b084a841 box12133_11_gram183_run0_eq (box12133_11_gram183_run32_eq)

def box12133_11_gram183 : Tree 12 := .close 60 0xb198b1a59185a1b481b4b1a451a45183ba51ba4154b85398a1b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a49384518343b1b5a1ba4154b85398ba85a8b4b1a451a4b3849384518343b1b5a1ba4154b85398ba85a8b4b1a4ba84b384938443b1b580b498b1985198ba859184b084a841
private theorem box12133_11_gram183_checked : box12133_11_gram183.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram181_right = true :=
  Tree.checkToFrom_close_eq box12133_11_gram183_run (by decide +kernel)

def box12133_11_gram181 : Tree 12 := .split 17 0x51a454b8b580b04343b14031b38443b1b38443b1b38443b1b1989184408343818031 4 8 (84289668374427) box12133_11_gram182 box12133_11_gram183
private theorem box12133_11_gram181_checked : box12133_11_gram181.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram177_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram181_run box12133_11_gram181_left_eq box12133_11_gram181_right_eq box12133_11_gram182_checked box12133_11_gram183_checked

def box12133_11_gram177 : Tree 12 := .split 0 0x0 1 8 (185896485884338) box12133_11_gram178 box12133_11_gram181
private theorem box12133_11_gram177_checked : box12133_11_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram155_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram177_run box12133_11_gram177_left_eq box12133_11_gram177_right_eq box12133_11_gram178_checked box12133_11_gram181_checked

def box12133_11_gram155 : Tree 12 := .split 1 0xb498 1 10 (48336613357174) box12133_11_gram156 box12133_11_gram177
theorem box12133_11_gram155_checked : box12133_11_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_11_gram145_right = true :=
  Tree.checkToFrom_split_eq box12133_11_gram155_run box12133_11_gram155_left_eq box12133_11_gram155_right_eq box12133_11_gram156_checked box12133_11_gram177_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
