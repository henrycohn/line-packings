module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_8_gram254_run : box12133_8_gram214_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram214_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram214_right

private def box12133_8_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram214_right 0 0 4 8 (99142224510928) false).map Grid.toRows)
private def box12133_8_gram254_left : Option (Grid 12) := box12133_8_gram254_leftRows.map Grid.ofRows
private theorem box12133_8_gram254_left_eq : splitChild? row12133Orientation.signs box12133_8_gram214_right 0 0 4 8 (99142224510928) false = box12133_8_gram254_left := by decide +kernel

private def box12133_8_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram214_right 0 0 4 8 (99142224510928) true).map Grid.toRows)
private def box12133_8_gram254_right : Option (Grid 12) := box12133_8_gram254_rightRows.map Grid.ofRows
private theorem box12133_8_gram254_right_eq : splitChild? row12133Orientation.signs box12133_8_gram214_right 0 0 4 8 (99142224510928) true = box12133_8_gram254_right := by decide +kernel

private def box12133_8_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram254_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_8_gram255_run0 : Option (Grid 12) := box12133_8_gram255_run0Rows.map Grid.ofRows
private theorem box12133_8_gram255_run0_eq : (box12133_8_gram254_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_8_gram255_run0 := by decide +kernel

private theorem box12133_8_gram255_run : box12133_8_gram254_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_8_gram255_run0 :=
  box12133_8_gram255_run0_eq

private def box12133_8_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram255_run0 0 0 1 10 (160892363325204) false).map Grid.toRows)
private def box12133_8_gram255_left : Option (Grid 12) := box12133_8_gram255_leftRows.map Grid.ofRows
private theorem box12133_8_gram255_left_eq : splitChild? row12133Orientation.signs box12133_8_gram255_run0 0 0 1 10 (160892363325204) false = box12133_8_gram255_left := by decide +kernel

private def box12133_8_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram255_run0 0 0 1 10 (160892363325204) true).map Grid.toRows)
private def box12133_8_gram255_right : Option (Grid 12) := box12133_8_gram255_rightRows.map Grid.ofRows
private theorem box12133_8_gram255_right_eq : splitChild? row12133Orientation.signs box12133_8_gram255_run0 0 0 1 10 (160892363325204) true = box12133_8_gram255_right := by decide +kernel

private theorem box12133_8_gram256_run : box12133_8_gram255_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram255_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram255_left

private def box12133_8_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram255_left 0 0 1 8 (161973164625161) false).map Grid.toRows)
private def box12133_8_gram256_left : Option (Grid 12) := box12133_8_gram256_leftRows.map Grid.ofRows
private theorem box12133_8_gram256_left_eq : splitChild? row12133Orientation.signs box12133_8_gram255_left 0 0 1 8 (161973164625161) false = box12133_8_gram256_left := by decide +kernel

private def box12133_8_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram255_left 0 0 1 8 (161973164625161) true).map Grid.toRows)
private def box12133_8_gram256_right : Option (Grid 12) := box12133_8_gram256_rightRows.map Grid.ofRows
private theorem box12133_8_gram256_right_eq : splitChild? row12133Orientation.signs box12133_8_gram255_left 0 0 1 8 (161973164625161) true = box12133_8_gram256_right := by decide +kernel

private def box12133_8_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram256_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_8_gram257_run0 : Option (Grid 12) := box12133_8_gram257_run0Rows.map Grid.ofRows
private theorem box12133_8_gram257_run0_eq : (box12133_8_gram256_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_8_gram257_run0 := by decide +kernel

private theorem box12133_8_gram257_run : box12133_8_gram256_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_8_gram257_run0 :=
  box12133_8_gram257_run0_eq

private def box12133_8_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram257_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram257_left : Option (Grid 12) := box12133_8_gram257_leftRows.map Grid.ofRows
private theorem box12133_8_gram257_left_eq : splitChild? row12133Orientation.signs box12133_8_gram257_run0 0 0 4 8 (60686629454510) false = box12133_8_gram257_left := by decide +kernel

private def box12133_8_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram257_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram257_right : Option (Grid 12) := box12133_8_gram257_rightRows.map Grid.ofRows
private theorem box12133_8_gram257_right_eq : splitChild? row12133Orientation.signs box12133_8_gram257_run0 0 0 4 8 (60686629454510) true = box12133_8_gram257_right := by decide +kernel

private def box12133_8_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram257_left.bind (run row12133Orientation.signs 3 0x9031b4989184))).map Grid.toRows)
private def box12133_8_gram258_run0 : Option (Grid 12) := box12133_8_gram258_run0Rows.map Grid.ofRows
private theorem box12133_8_gram258_run0_eq : (box12133_8_gram257_left.bind (run row12133Orientation.signs 3 0x9031b4989184)) = box12133_8_gram258_run0 := by decide +kernel

private theorem box12133_8_gram258_run : box12133_8_gram257_left.bind (run row12133Orientation.signs 3 0x9031b4989184) = box12133_8_gram258_run0 :=
  box12133_8_gram258_run0_eq

private def box12133_8_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram258_run0 0 0 1 10 (137782141837352) false).map Grid.toRows)
private def box12133_8_gram258_left : Option (Grid 12) := box12133_8_gram258_leftRows.map Grid.ofRows
private theorem box12133_8_gram258_left_eq : splitChild? row12133Orientation.signs box12133_8_gram258_run0 0 0 1 10 (137782141837352) false = box12133_8_gram258_left := by decide +kernel

private def box12133_8_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram258_run0 0 0 1 10 (137782141837352) true).map Grid.toRows)
private def box12133_8_gram258_right : Option (Grid 12) := box12133_8_gram258_rightRows.map Grid.ofRows
private theorem box12133_8_gram258_right_eq : splitChild? row12133Orientation.signs box12133_8_gram258_run0 0 0 1 10 (137782141837352) true = box12133_8_gram258_right := by decide +kernel

private theorem box12133_8_gram259_run : box12133_8_gram258_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram258_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram258_left

private def box12133_8_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram258_left 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram259_left : Option (Grid 12) := box12133_8_gram259_leftRows.map Grid.ofRows
private theorem box12133_8_gram259_left_eq : splitChild? row12133Orientation.signs box12133_8_gram258_left 0 0 1 8 (139403343787288) false = box12133_8_gram259_left := by decide +kernel

private def box12133_8_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram258_left 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram259_right : Option (Grid 12) := box12133_8_gram259_rightRows.map Grid.ofRows
private theorem box12133_8_gram259_right_eq : splitChild? row12133Orientation.signs box12133_8_gram258_left 0 0 1 8 (139403343787288) true = box12133_8_gram259_right := by decide +kernel

private def box12133_8_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram259_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031))).map Grid.toRows)
private def box12133_8_gram260_run0 : Option (Grid 12) := box12133_8_gram260_run0Rows.map Grid.ofRows
private theorem box12133_8_gram260_run0_eq : (box12133_8_gram259_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031)) = box12133_8_gram260_run0 := by decide +kernel

private theorem box12133_8_gram260_run : box12133_8_gram259_left.bind (run row12133Orientation.signs 6 0xb580b0989084908140818031) = box12133_8_gram260_run0 :=
  box12133_8_gram260_run0_eq

private def box12133_8_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram260_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram260_left : Option (Grid 12) := box12133_8_gram260_leftRows.map Grid.ofRows
private theorem box12133_8_gram260_left_eq : splitChild? row12133Orientation.signs box12133_8_gram260_run0 0 0 4 8 (41458831926301) false = box12133_8_gram260_left := by decide +kernel

private def box12133_8_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram260_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram260_right : Option (Grid 12) := box12133_8_gram260_rightRows.map Grid.ofRows
private theorem box12133_8_gram260_right_eq : splitChild? row12133Orientation.signs box12133_8_gram260_run0 0 0 4 8 (41458831926301) true = box12133_8_gram260_right := by decide +kernel

private def box12133_8_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram260_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184))).map Grid.toRows)
private def box12133_8_gram261_run0 : Option (Grid 12) := box12133_8_gram261_run0Rows.map Grid.ofRows
private theorem box12133_8_gram261_run0_eq : (box12133_8_gram260_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184)) = box12133_8_gram261_run0 := by decide +kernel

private theorem box12133_8_gram261_run : box12133_8_gram260_left.bind (run row12133Orientation.signs 6 0x805151a951a4a94154b89184) = box12133_8_gram261_run0 :=
  box12133_8_gram261_run0_eq

def box12133_8_gram261 : Tree 12 := .close 6 0x805151a951a4a94154b89184
private theorem box12133_8_gram261_checked : box12133_8_gram261.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram260_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram261_run (by decide +kernel)

private def box12133_8_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram260_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_8_gram262_run0 : Option (Grid 12) := box12133_8_gram262_run0Rows.map Grid.ofRows
private theorem box12133_8_gram262_run0_eq : (box12133_8_gram260_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_8_gram262_run0 := by decide +kernel

private theorem box12133_8_gram262_run : box12133_8_gram260_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_8_gram262_run0 :=
  box12133_8_gram262_run0_eq

def box12133_8_gram262 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_8_gram262_checked : box12133_8_gram262.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram260_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram262_run (by decide +kernel)

def box12133_8_gram260 : Tree 12 := .split 6 0xb580b0989084908140818031 4 8 (41458831926301) box12133_8_gram261 box12133_8_gram262
private theorem box12133_8_gram260_checked : box12133_8_gram260.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram259_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram260_run box12133_8_gram260_left_eq box12133_8_gram260_right_eq box12133_8_gram261_checked box12133_8_gram262_checked

private def box12133_8_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram259_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b493b580b0989381a941903193849184938143818031))).map Grid.toRows)
private def box12133_8_gram263_run0 : Option (Grid 12) := box12133_8_gram263_run0Rows.map Grid.ofRows
private theorem box12133_8_gram263_run0_eq : (box12133_8_gram259_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b493b580b0989381a941903193849184938143818031)) = box12133_8_gram263_run0 := by decide +kernel

private theorem box12133_8_gram263_run : box12133_8_gram259_right.bind (run row12133Orientation.signs 15 0x805151a951a454b8b493b580b0989381a941903193849184938143818031) = box12133_8_gram263_run0 :=
  box12133_8_gram263_run0_eq

def box12133_8_gram263 : Tree 12 := .close 15 0x805151a951a454b8b493b580b0989381a941903193849184938143818031
private theorem box12133_8_gram263_checked : box12133_8_gram263.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram259_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram263_run (by decide +kernel)

def box12133_8_gram259 : Tree 12 := .split 0 0x0 1 8 (139403343787288) box12133_8_gram260 box12133_8_gram263
private theorem box12133_8_gram259_checked : box12133_8_gram259.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram258_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram259_run box12133_8_gram259_left_eq box12133_8_gram259_right_eq box12133_8_gram260_checked box12133_8_gram263_checked

private def box12133_8_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram258_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_8_gram264_run0 : Option (Grid 12) := box12133_8_gram264_run0Rows.map Grid.ofRows
private theorem box12133_8_gram264_run0_eq : (box12133_8_gram258_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_8_gram264_run0 := by decide +kernel

private theorem box12133_8_gram264_run : box12133_8_gram258_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_8_gram264_run0 :=
  box12133_8_gram264_run0_eq

private def box12133_8_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram264_run0 0 0 1 8 (138302141790486) false).map Grid.toRows)
private def box12133_8_gram264_left : Option (Grid 12) := box12133_8_gram264_leftRows.map Grid.ofRows
private theorem box12133_8_gram264_left_eq : splitChild? row12133Orientation.signs box12133_8_gram264_run0 0 0 1 8 (138302141790486) false = box12133_8_gram264_left := by decide +kernel

private def box12133_8_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram264_run0 0 0 1 8 (138302141790486) true).map Grid.toRows)
private def box12133_8_gram264_right : Option (Grid 12) := box12133_8_gram264_rightRows.map Grid.ofRows
private theorem box12133_8_gram264_right_eq : splitChild? row12133Orientation.signs box12133_8_gram264_run0 0 0 1 8 (138302141790486) true = box12133_8_gram264_right := by decide +kernel

private def box12133_8_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram264_left.bind (run row12133Orientation.signs 10 0xa15454835183538053a95398a391938143818031))).map Grid.toRows)
private def box12133_8_gram265_run0 : Option (Grid 12) := box12133_8_gram265_run0Rows.map Grid.ofRows
private theorem box12133_8_gram265_run0_eq : (box12133_8_gram264_left.bind (run row12133Orientation.signs 10 0xa15454835183538053a95398a391938143818031)) = box12133_8_gram265_run0 := by decide +kernel

private theorem box12133_8_gram265_run : box12133_8_gram264_left.bind (run row12133Orientation.signs 10 0xa15454835183538053a95398a391938143818031) = box12133_8_gram265_run0 :=
  box12133_8_gram265_run0_eq

def box12133_8_gram265 : Tree 12 := .close 10 0xa15454835183538053a95398a391938143818031
private theorem box12133_8_gram265_checked : box12133_8_gram265.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram264_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram265_run (by decide +kernel)

private def box12133_8_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram264_right.bind (run row12133Orientation.signs 3 0xa95151a95198))).map Grid.toRows)
private def box12133_8_gram266_run0 : Option (Grid 12) := box12133_8_gram266_run0Rows.map Grid.ofRows
private theorem box12133_8_gram266_run0_eq : (box12133_8_gram264_right.bind (run row12133Orientation.signs 3 0xa95151a95198)) = box12133_8_gram266_run0 := by decide +kernel

private theorem box12133_8_gram266_run : box12133_8_gram264_right.bind (run row12133Orientation.signs 3 0xa95151a95198) = box12133_8_gram266_run0 :=
  box12133_8_gram266_run0_eq

def box12133_8_gram266 : Tree 12 := .close 3 0xa95151a95198
private theorem box12133_8_gram266_checked : box12133_8_gram266.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram264_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram266_run (by decide +kernel)

def box12133_8_gram264 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (138302141790486) box12133_8_gram265 box12133_8_gram266
private theorem box12133_8_gram264_checked : box12133_8_gram264.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram258_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram264_run box12133_8_gram264_left_eq box12133_8_gram264_right_eq box12133_8_gram265_checked box12133_8_gram266_checked

def box12133_8_gram258 : Tree 12 := .split 3 0x9031b4989184 1 10 (137782141837352) box12133_8_gram259 box12133_8_gram264
private theorem box12133_8_gram258_checked : box12133_8_gram258.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram257_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram258_run box12133_8_gram258_left_eq box12133_8_gram258_right_eq box12133_8_gram259_checked box12133_8_gram264_checked

private def box12133_8_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram257_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_8_gram267_run0 : Option (Grid 12) := box12133_8_gram267_run0Rows.map Grid.ofRows
private theorem box12133_8_gram267_run0_eq : (box12133_8_gram257_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_8_gram267_run0 := by decide +kernel

private theorem box12133_8_gram267_run : box12133_8_gram257_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_8_gram267_run0 :=
  box12133_8_gram267_run0_eq

private def box12133_8_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram267_run0 0 0 1 10 (137782141837352) false).map Grid.toRows)
private def box12133_8_gram267_left : Option (Grid 12) := box12133_8_gram267_leftRows.map Grid.ofRows
private theorem box12133_8_gram267_left_eq : splitChild? row12133Orientation.signs box12133_8_gram267_run0 0 0 1 10 (137782141837352) false = box12133_8_gram267_left := by decide +kernel

private def box12133_8_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram267_run0 0 0 1 10 (137782141837352) true).map Grid.toRows)
private def box12133_8_gram267_right : Option (Grid 12) := box12133_8_gram267_rightRows.map Grid.ofRows
private theorem box12133_8_gram267_right_eq : splitChild? row12133Orientation.signs box12133_8_gram267_run0 0 0 1 10 (137782141837352) true = box12133_8_gram267_right := by decide +kernel

private def box12133_8_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram267_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_8_gram268_run0 : Option (Grid 12) := box12133_8_gram268_run0Rows.map Grid.ofRows
private theorem box12133_8_gram268_run0_eq : (box12133_8_gram267_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_8_gram268_run0 := by decide +kernel

private theorem box12133_8_gram268_run : box12133_8_gram267_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_8_gram268_run0 :=
  box12133_8_gram268_run0_eq

private def box12133_8_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram268_run0 0 0 1 8 (139403343787288) false).map Grid.toRows)
private def box12133_8_gram268_left : Option (Grid 12) := box12133_8_gram268_leftRows.map Grid.ofRows
private theorem box12133_8_gram268_left_eq : splitChild? row12133Orientation.signs box12133_8_gram268_run0 0 0 1 8 (139403343787288) false = box12133_8_gram268_left := by decide +kernel

private def box12133_8_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram268_run0 0 0 1 8 (139403343787288) true).map Grid.toRows)
private def box12133_8_gram268_right : Option (Grid 12) := box12133_8_gram268_rightRows.map Grid.ofRows
private theorem box12133_8_gram268_right_eq : splitChild? row12133Orientation.signs box12133_8_gram268_run0 0 0 1 8 (139403343787288) true = box12133_8_gram268_right := by decide +kernel

private def box12133_8_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram268_left.bind (run row12133Orientation.signs 19 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b1989184b0844081a8418031))).map Grid.toRows)
private def box12133_8_gram269_run0 : Option (Grid 12) := box12133_8_gram269_run0Rows.map Grid.ofRows
private theorem box12133_8_gram269_run0_eq : (box12133_8_gram268_left.bind (run row12133Orientation.signs 19 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b1989184b0844081a8418031)) = box12133_8_gram269_run0 := by decide +kernel

private theorem box12133_8_gram269_run : box12133_8_gram268_left.bind (run row12133Orientation.signs 19 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b1989184b0844081a8418031) = box12133_8_gram269_run0 :=
  box12133_8_gram269_run0_eq

def box12133_8_gram269 : Tree 12 := .close 19 0xa072a2b172b1b2a1ba81a251b73151b8b1a451a454b8ba85b580b1989184b0844081a8418031
private theorem box12133_8_gram269_checked : box12133_8_gram269.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram268_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram269_run (by decide +kernel)

private def box12133_8_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram268_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b271ba41ba85b1a4b243a8b1b5814251b73154b851b8ba85b1a4b5804210b198ba85b3849184b08443814081a8418031))).map Grid.toRows)
private def box12133_8_gram270_run0 : Option (Grid 12) := box12133_8_gram270_run0Rows.map Grid.ofRows
private theorem box12133_8_gram270_run0_eq : (box12133_8_gram268_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b271ba41ba85b1a4b243a8b1b5814251b73154b851b8ba85b1a4b5804210b198ba85b3849184b08443814081a8418031)) = box12133_8_gram270_run0 := by decide +kernel

private theorem box12133_8_gram270_run : box12133_8_gram268_right.bind (run row12133Orientation.signs 27 0xa072a2b172b1b271ba41ba85b1a4b243a8b1b5814251b73154b851b8ba85b1a4b5804210b198ba85b3849184b08443814081a8418031) = box12133_8_gram270_run0 :=
  box12133_8_gram270_run0_eq

def box12133_8_gram270 : Tree 12 := .close 27 0xa072a2b172b1b271ba41ba85b1a4b243a8b1b5814251b73154b851b8ba85b1a4b5804210b198ba85b3849184b08443814081a8418031
private theorem box12133_8_gram270_checked : box12133_8_gram270.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram268_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram270_run (by decide +kernel)

def box12133_8_gram268 : Tree 12 := .split 1 0xba84 1 8 (139403343787288) box12133_8_gram269 box12133_8_gram270
private theorem box12133_8_gram268_checked : box12133_8_gram268.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram267_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram268_run box12133_8_gram268_left_eq box12133_8_gram268_right_eq box12133_8_gram269_checked box12133_8_gram270_checked

private def box12133_8_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram267_right.bind (run row12133Orientation.signs 10 0x108551a454b8b581b1a4ba94ba8551a4a941a841))).map Grid.toRows)
private def box12133_8_gram271_run0 : Option (Grid 12) := box12133_8_gram271_run0Rows.map Grid.ofRows
private theorem box12133_8_gram271_run0_eq : (box12133_8_gram267_right.bind (run row12133Orientation.signs 10 0x108551a454b8b581b1a4ba94ba8551a4a941a841)) = box12133_8_gram271_run0 := by decide +kernel

private theorem box12133_8_gram271_run : box12133_8_gram267_right.bind (run row12133Orientation.signs 10 0x108551a454b8b581b1a4ba94ba8551a4a941a841) = box12133_8_gram271_run0 :=
  box12133_8_gram271_run0_eq

def box12133_8_gram271 : Tree 12 := .close 10 0x108551a454b8b581b1a4ba94ba8551a4a941a841
private theorem box12133_8_gram271_checked : box12133_8_gram271.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram267_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram271_run (by decide +kernel)

def box12133_8_gram267 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (137782141837352) box12133_8_gram268 box12133_8_gram271
private theorem box12133_8_gram267_checked : box12133_8_gram267.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram257_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram267_run box12133_8_gram267_left_eq box12133_8_gram267_right_eq box12133_8_gram268_checked box12133_8_gram271_checked

def box12133_8_gram257 : Tree 12 := .split 1 0x8031 4 8 (60686629454510) box12133_8_gram258 box12133_8_gram267
private theorem box12133_8_gram257_checked : box12133_8_gram257.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram256_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram257_run box12133_8_gram257_left_eq box12133_8_gram257_right_eq box12133_8_gram258_checked box12133_8_gram267_checked

private def box12133_8_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram256_right.bind (run row12133Orientation.signs 2 0xa9418031))).map Grid.toRows)
private def box12133_8_gram272_run0 : Option (Grid 12) := box12133_8_gram272_run0Rows.map Grid.ofRows
private theorem box12133_8_gram272_run0_eq : (box12133_8_gram256_right.bind (run row12133Orientation.signs 2 0xa9418031)) = box12133_8_gram272_run0 := by decide +kernel

private theorem box12133_8_gram272_run : box12133_8_gram256_right.bind (run row12133Orientation.signs 2 0xa9418031) = box12133_8_gram272_run0 :=
  box12133_8_gram272_run0_eq

private def box12133_8_gram272_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram272_run0 0 0 4 8 (64613075098703) false).map Grid.toRows)
private def box12133_8_gram272_left : Option (Grid 12) := box12133_8_gram272_leftRows.map Grid.ofRows
private theorem box12133_8_gram272_left_eq : splitChild? row12133Orientation.signs box12133_8_gram272_run0 0 0 4 8 (64613075098703) false = box12133_8_gram272_left := by decide +kernel

private def box12133_8_gram272_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram272_run0 0 0 4 8 (64613075098703) true).map Grid.toRows)
private def box12133_8_gram272_right : Option (Grid 12) := box12133_8_gram272_rightRows.map Grid.ofRows
private theorem box12133_8_gram272_right_eq : splitChild? row12133Orientation.signs box12133_8_gram272_run0 0 0 4 8 (64613075098703) true = box12133_8_gram272_right := by decide +kernel

private def box12133_8_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram272_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_8_gram273_run0 : Option (Grid 12) := box12133_8_gram273_run0Rows.map Grid.ofRows
private theorem box12133_8_gram273_run0_eq : (box12133_8_gram272_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184)) = box12133_8_gram273_run0 := by decide +kernel

private theorem box12133_8_gram273_run : box12133_8_gram272_left.bind (run row12133Orientation.signs 8 0x51a4549151a95198a194a941a1949184) = box12133_8_gram273_run0 :=
  box12133_8_gram273_run0_eq

def box12133_8_gram273 : Tree 12 := .close 8 0x51a4549151a95198a194a941a1949184
private theorem box12133_8_gram273_checked : box12133_8_gram273.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram272_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram273_run (by decide +kernel)

private def box12133_8_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram272_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184))).map Grid.toRows)
private def box12133_8_gram274_run0 : Option (Grid 12) := box12133_8_gram274_run0Rows.map Grid.ofRows
private theorem box12133_8_gram274_run0_eq : (box12133_8_gram272_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184)) = box12133_8_gram274_run0 := by decide +kernel

private theorem box12133_8_gram274_run : box12133_8_gram272_right.bind (run row12133Orientation.signs 8 0xb580b0844031ba9443b1b498b1989184) = box12133_8_gram274_run0 :=
  box12133_8_gram274_run0_eq

private def box12133_8_gram274_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram274_run0 0 0 1 10 (137782141837352) false).map Grid.toRows)
private def box12133_8_gram274_left : Option (Grid 12) := box12133_8_gram274_leftRows.map Grid.ofRows
private theorem box12133_8_gram274_left_eq : splitChild? row12133Orientation.signs box12133_8_gram274_run0 0 0 1 10 (137782141837352) false = box12133_8_gram274_left := by decide +kernel

private def box12133_8_gram274_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram274_run0 0 0 1 10 (137782141837352) true).map Grid.toRows)
private def box12133_8_gram274_right : Option (Grid 12) := box12133_8_gram274_rightRows.map Grid.ofRows
private theorem box12133_8_gram274_right_eq : splitChild? row12133Orientation.signs box12133_8_gram274_run0 0 0 1 10 (137782141837352) true = box12133_8_gram274_right := by decide +kernel

private theorem box12133_8_gram275_run : box12133_8_gram274_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram274_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram274_left

private def box12133_8_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram274_left 0 0 1 8 (184542985463034) false).map Grid.toRows)
private def box12133_8_gram275_left : Option (Grid 12) := box12133_8_gram275_leftRows.map Grid.ofRows
private theorem box12133_8_gram275_left_eq : splitChild? row12133Orientation.signs box12133_8_gram274_left 0 0 1 8 (184542985463034) false = box12133_8_gram275_left := by decide +kernel

private def box12133_8_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram274_left 0 0 1 8 (184542985463034) true).map Grid.toRows)
private def box12133_8_gram275_right : Option (Grid 12) := box12133_8_gram275_rightRows.map Grid.ofRows
private theorem box12133_8_gram275_right_eq : splitChild? row12133Orientation.signs box12133_8_gram274_left 0 0 1 8 (184542985463034) true = box12133_8_gram275_right := by decide +kernel

private def box12133_8_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram275_left.bind (run row12133Orientation.signs 15 0x84b1b4a1ba41b198ba85a1b481b4b1a4b580b198ba85b0844081a8418031))).map Grid.toRows)
private def box12133_8_gram276_run0 : Option (Grid 12) := box12133_8_gram276_run0Rows.map Grid.ofRows
private theorem box12133_8_gram276_run0_eq : (box12133_8_gram275_left.bind (run row12133Orientation.signs 15 0x84b1b4a1ba41b198ba85a1b481b4b1a4b580b198ba85b0844081a8418031)) = box12133_8_gram276_run0 := by decide +kernel

private theorem box12133_8_gram276_run : box12133_8_gram275_left.bind (run row12133Orientation.signs 15 0x84b1b4a1ba41b198ba85a1b481b4b1a4b580b198ba85b0844081a8418031) = box12133_8_gram276_run0 :=
  box12133_8_gram276_run0_eq

def box12133_8_gram276 : Tree 12 := .close 15 0x84b1b4a1ba41b198ba85a1b481b4b1a4b580b198ba85b0844081a8418031
private theorem box12133_8_gram276_checked : box12133_8_gram276.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram275_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram276_run (by decide +kernel)

private def box12133_8_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram275_right.bind (run row12133Orientation.signs 10 0xb185b1a451a4519454b154a1ba71b19851989184))).map Grid.toRows)
private def box12133_8_gram277_run0 : Option (Grid 12) := box12133_8_gram277_run0Rows.map Grid.ofRows
private theorem box12133_8_gram277_run0_eq : (box12133_8_gram275_right.bind (run row12133Orientation.signs 10 0xb185b1a451a4519454b154a1ba71b19851989184)) = box12133_8_gram277_run0 := by decide +kernel

private theorem box12133_8_gram277_run : box12133_8_gram275_right.bind (run row12133Orientation.signs 10 0xb185b1a451a4519454b154a1ba71b19851989184) = box12133_8_gram277_run0 :=
  box12133_8_gram277_run0_eq

def box12133_8_gram277 : Tree 12 := .close 10 0xb185b1a451a4519454b154a1ba71b19851989184
private theorem box12133_8_gram277_checked : box12133_8_gram277.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram275_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram277_run (by decide +kernel)

def box12133_8_gram275 : Tree 12 := .split 0 0x0 1 8 (184542985463034) box12133_8_gram276 box12133_8_gram277
private theorem box12133_8_gram275_checked : box12133_8_gram275.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram274_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram275_run box12133_8_gram275_left_eq box12133_8_gram275_right_eq box12133_8_gram276_checked box12133_8_gram277_checked

private def box12133_8_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram274_right.bind (run row12133Orientation.signs 8 0x705275b172b1b7a1ba4151b8b1a4ba71))).map Grid.toRows)
private def box12133_8_gram278_run0 : Option (Grid 12) := box12133_8_gram278_run0Rows.map Grid.ofRows
private theorem box12133_8_gram278_run0_eq : (box12133_8_gram274_right.bind (run row12133Orientation.signs 8 0x705275b172b1b7a1ba4151b8b1a4ba71)) = box12133_8_gram278_run0 := by decide +kernel

private theorem box12133_8_gram278_run : box12133_8_gram274_right.bind (run row12133Orientation.signs 8 0x705275b172b1b7a1ba4151b8b1a4ba71) = box12133_8_gram278_run0 :=
  box12133_8_gram278_run0_eq

def box12133_8_gram278 : Tree 12 := .close 8 0x705275b172b1b7a1ba4151b8b1a4ba71
private theorem box12133_8_gram278_checked : box12133_8_gram278.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram274_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram278_run (by decide +kernel)

def box12133_8_gram274 : Tree 12 := .split 8 0xb580b0844031ba9443b1b498b1989184 1 10 (137782141837352) box12133_8_gram275 box12133_8_gram278
private theorem box12133_8_gram274_checked : box12133_8_gram274.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram272_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram274_run box12133_8_gram274_left_eq box12133_8_gram274_right_eq box12133_8_gram275_checked box12133_8_gram278_checked

def box12133_8_gram272 : Tree 12 := .split 2 0xa9418031 4 8 (64613075098703) box12133_8_gram273 box12133_8_gram274
private theorem box12133_8_gram272_checked : box12133_8_gram272.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram256_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram272_run box12133_8_gram272_left_eq box12133_8_gram272_right_eq box12133_8_gram273_checked box12133_8_gram274_checked

def box12133_8_gram256 : Tree 12 := .split 0 0x0 1 8 (161973164625161) box12133_8_gram257 box12133_8_gram272
private theorem box12133_8_gram256_checked : box12133_8_gram256.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram255_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram256_run box12133_8_gram256_left_eq box12133_8_gram256_right_eq box12133_8_gram257_checked box12133_8_gram272_checked

private def box12133_8_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram255_right.bind (run row12133Orientation.signs 3 0x91a4a941a341))).map Grid.toRows)
private def box12133_8_gram279_run0 : Option (Grid 12) := box12133_8_gram279_run0Rows.map Grid.ofRows
private theorem box12133_8_gram279_run0_eq : (box12133_8_gram255_right.bind (run row12133Orientation.signs 3 0x91a4a941a341)) = box12133_8_gram279_run0 := by decide +kernel

private theorem box12133_8_gram279_run : box12133_8_gram255_right.bind (run row12133Orientation.signs 3 0x91a4a941a341) = box12133_8_gram279_run0 :=
  box12133_8_gram279_run0_eq

private def box12133_8_gram279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram279_run0 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram279_left : Option (Grid 12) := box12133_8_gram279_leftRows.map Grid.ofRows
private theorem box12133_8_gram279_left_eq : splitChild? row12133Orientation.signs box12133_8_gram279_run0 0 0 4 8 (60686629454510) false = box12133_8_gram279_left := by decide +kernel

private def box12133_8_gram279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram279_run0 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram279_right : Option (Grid 12) := box12133_8_gram279_rightRows.map Grid.ofRows
private theorem box12133_8_gram279_right_eq : splitChild? row12133Orientation.signs box12133_8_gram279_run0 0 0 4 8 (60686629454510) true = box12133_8_gram279_right := by decide +kernel

private def box12133_8_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram279_left.bind (run row12133Orientation.signs 12 0xa1949184a9b38491a391ba819381ba71b198a19481949184))).map Grid.toRows)
private def box12133_8_gram280_run0 : Option (Grid 12) := box12133_8_gram280_run0Rows.map Grid.ofRows
private theorem box12133_8_gram280_run0_eq : (box12133_8_gram279_left.bind (run row12133Orientation.signs 12 0xa1949184a9b38491a391ba819381ba71b198a19481949184)) = box12133_8_gram280_run0 := by decide +kernel

private theorem box12133_8_gram280_run : box12133_8_gram279_left.bind (run row12133Orientation.signs 12 0xa1949184a9b38491a391ba819381ba71b198a19481949184) = box12133_8_gram280_run0 :=
  box12133_8_gram280_run0_eq

def box12133_8_gram280 : Tree 12 := .close 12 0xa1949184a9b38491a391ba819381ba71b198a19481949184
private theorem box12133_8_gram280_checked : box12133_8_gram280.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram279_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram280_run (by decide +kernel)

private def box12133_8_gram281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram279_right.bind (run row12133Orientation.signs 10 0x5198b1a491a4ba948194ba71a94151a4b184b498))).map Grid.toRows)
private def box12133_8_gram281_run0 : Option (Grid 12) := box12133_8_gram281_run0Rows.map Grid.ofRows
private theorem box12133_8_gram281_run0_eq : (box12133_8_gram279_right.bind (run row12133Orientation.signs 10 0x5198b1a491a4ba948194ba71a94151a4b184b498)) = box12133_8_gram281_run0 := by decide +kernel

private theorem box12133_8_gram281_run : box12133_8_gram279_right.bind (run row12133Orientation.signs 10 0x5198b1a491a4ba948194ba71a94151a4b184b498) = box12133_8_gram281_run0 :=
  box12133_8_gram281_run0_eq

private def box12133_8_gram281_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram281_run0 0 0 1 8 (153406150696623) false).map Grid.toRows)
private def box12133_8_gram281_left : Option (Grid 12) := box12133_8_gram281_leftRows.map Grid.ofRows
private theorem box12133_8_gram281_left_eq : splitChild? row12133Orientation.signs box12133_8_gram281_run0 0 0 1 8 (153406150696623) false = box12133_8_gram281_left := by decide +kernel

private def box12133_8_gram281_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram281_run0 0 0 1 8 (153406150696623) true).map Grid.toRows)
private def box12133_8_gram281_right : Option (Grid 12) := box12133_8_gram281_rightRows.map Grid.ofRows
private theorem box12133_8_gram281_right_eq : splitChild? row12133Orientation.signs box12133_8_gram281_run0 0 0 1 8 (153406150696623) true = box12133_8_gram281_right := by decide +kernel

private def box12133_8_gram282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram281_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198))).map Grid.toRows)
private def box12133_8_gram282_run0 : Option (Grid 12) := box12133_8_gram282_run0Rows.map Grid.ofRows
private theorem box12133_8_gram282_run0_eq : (box12133_8_gram281_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198)) = box12133_8_gram282_run0 := by decide +kernel

private theorem box12133_8_gram282_run : box12133_8_gram281_left.bind (run row12133Orientation.signs 4 0x51a454b8b581b198) = box12133_8_gram282_run0 :=
  box12133_8_gram282_run0_eq

def box12133_8_gram282 : Tree 12 := .close 4 0x51a454b8b581b198
private theorem box12133_8_gram282_checked : box12133_8_gram282.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram281_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram282_run (by decide +kernel)

private def box12133_8_gram283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram281_right.bind (run row12133Orientation.signs 11 0x705272b1b7a175a1ba41b19851989185b1a4a183ba81))).map Grid.toRows)
private def box12133_8_gram283_run0 : Option (Grid 12) := box12133_8_gram283_run0Rows.map Grid.ofRows
private theorem box12133_8_gram283_run0_eq : (box12133_8_gram281_right.bind (run row12133Orientation.signs 11 0x705272b1b7a175a1ba41b19851989185b1a4a183ba81)) = box12133_8_gram283_run0 := by decide +kernel

private theorem box12133_8_gram283_run : box12133_8_gram281_right.bind (run row12133Orientation.signs 11 0x705272b1b7a175a1ba41b19851989185b1a4a183ba81) = box12133_8_gram283_run0 :=
  box12133_8_gram283_run0_eq

def box12133_8_gram283 : Tree 12 := .close 11 0x705272b1b7a175a1ba41b19851989185b1a4a183ba81
private theorem box12133_8_gram283_checked : box12133_8_gram283.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram281_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram283_run (by decide +kernel)

def box12133_8_gram281 : Tree 12 := .split 10 0x5198b1a491a4ba948194ba71a94151a4b184b498 1 8 (153406150696623) box12133_8_gram282 box12133_8_gram283
private theorem box12133_8_gram281_checked : box12133_8_gram281.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram279_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram281_run box12133_8_gram281_left_eq box12133_8_gram281_right_eq box12133_8_gram282_checked box12133_8_gram283_checked

def box12133_8_gram279 : Tree 12 := .split 3 0x91a4a941a341 4 8 (60686629454510) box12133_8_gram280 box12133_8_gram281
private theorem box12133_8_gram279_checked : box12133_8_gram279.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram255_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram279_run box12133_8_gram279_left_eq box12133_8_gram279_right_eq box12133_8_gram280_checked box12133_8_gram281_checked

def box12133_8_gram255 : Tree 12 := .split 1 0x9184 1 10 (160892363325204) box12133_8_gram256 box12133_8_gram279
private theorem box12133_8_gram255_checked : box12133_8_gram255.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram254_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram255_run box12133_8_gram255_left_eq box12133_8_gram255_right_eq box12133_8_gram256_checked box12133_8_gram279_checked

private def box12133_8_gram284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram254_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_8_gram284_run0 : Option (Grid 12) := box12133_8_gram284_run0Rows.map Grid.ofRows
private theorem box12133_8_gram284_run0_eq : (box12133_8_gram254_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498)) = box12133_8_gram284_run0 := by decide +kernel

private theorem box12133_8_gram284_run : box12133_8_gram254_right.bind (run row12133Orientation.signs 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498) = box12133_8_gram284_run0 :=
  box12133_8_gram284_run0_eq

def box12133_8_gram284 : Tree 12 := .close 10 0x84b9b49884b9b49884b9b49884b9b49884b9b498
private theorem box12133_8_gram284_checked : box12133_8_gram284.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram254_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram284_run (by decide +kernel)

def box12133_8_gram254 : Tree 12 := .split 0 0x0 4 8 (99142224510928) box12133_8_gram255 box12133_8_gram284
theorem box12133_8_gram254_checked : box12133_8_gram254.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram214_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram254_run box12133_8_gram254_left_eq box12133_8_gram254_right_eq box12133_8_gram255_checked box12133_8_gram284_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
