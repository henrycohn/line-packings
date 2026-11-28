module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_17_gram250_run : box27686_17_gram249_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram249_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram249_left

private def box27686_17_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram249_left 0 0 3 7 (-7504690975634) false).map Grid.toRows)
private def box27686_17_gram250_left : Option (Grid 12) := box27686_17_gram250_leftRows.map Grid.ofRows
private theorem box27686_17_gram250_left_eq : splitChild? row27686Orientation.signs box27686_17_gram249_left 0 0 3 7 (-7504690975634) false = box27686_17_gram250_left := by decide +kernel

private def box27686_17_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram249_left 0 0 3 7 (-7504690975634) true).map Grid.toRows)
private def box27686_17_gram250_right : Option (Grid 12) := box27686_17_gram250_rightRows.map Grid.ofRows
private theorem box27686_17_gram250_right_eq : splitChild? row27686Orientation.signs box27686_17_gram249_left 0 0 3 7 (-7504690975634) true = box27686_17_gram250_right := by decide +kernel

private theorem box27686_17_gram251_run : box27686_17_gram250_left.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram250_left :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram250_left

private def box27686_17_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram250_left 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram251_left : Option (Grid 12) := box27686_17_gram251_leftRows.map Grid.ofRows
private theorem box27686_17_gram251_left_eq : splitChild? row27686Orientation.signs box27686_17_gram250_left 0 0 1 7 (-91901038730147) false = box27686_17_gram251_left := by decide +kernel

private def box27686_17_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram250_left 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram251_right : Option (Grid 12) := box27686_17_gram251_rightRows.map Grid.ofRows
private theorem box27686_17_gram251_right_eq : splitChild? row27686Orientation.signs box27686_17_gram250_left 0 0 1 7 (-91901038730147) true = box27686_17_gram251_right := by decide +kernel

private def box27686_17_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram251_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_17_gram252_run0 : Option (Grid 12) := box27686_17_gram252_run0Rows.map Grid.ofRows
private theorem box27686_17_gram252_run0_eq : (box27686_17_gram251_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram252_run0 := by decide +kernel

private theorem box27686_17_gram252_run : box27686_17_gram251_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram252_run0 :=
  box27686_17_gram252_run0_eq

private def box27686_17_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram252_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram252_left : Option (Grid 12) := box27686_17_gram252_leftRows.map Grid.ofRows
private theorem box27686_17_gram252_left_eq : splitChild? row27686Orientation.signs box27686_17_gram252_run0 0 0 1 10 (45816331701842) false = box27686_17_gram252_left := by decide +kernel

private def box27686_17_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram252_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram252_right : Option (Grid 12) := box27686_17_gram252_rightRows.map Grid.ofRows
private theorem box27686_17_gram252_right_eq : splitChild? row27686Orientation.signs box27686_17_gram252_run0 0 0 1 10 (45816331701842) true = box27686_17_gram252_right := by decide +kernel

private def box27686_17_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram252_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_17_gram253_run0 : Option (Grid 12) := box27686_17_gram253_run0Rows.map Grid.ofRows
private theorem box27686_17_gram253_run0_eq : (box27686_17_gram252_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371)) = box27686_17_gram253_run0 := by decide +kernel

private theorem box27686_17_gram253_run : box27686_17_gram252_left.bind (run row27686Orientation.signs 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371) = box27686_17_gram253_run0 :=
  box27686_17_gram253_run0_eq

def box27686_17_gram253 : Tree 12 := .close 16 0x874184909810917484939783807387a1983084a78173807387a187a3a471a371
private theorem box27686_17_gram253_checked : box27686_17_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram252_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram253_run (by decide +kernel)

private def box27686_17_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram252_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram254_run0 : Option (Grid 12) := box27686_17_gram254_run0Rows.map Grid.ofRows
private theorem box27686_17_gram254_run0_eq : (box27686_17_gram252_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_17_gram254_run0 := by decide +kernel

private theorem box27686_17_gram254_run : box27686_17_gram252_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_17_gram254_run0 :=
  box27686_17_gram254_run0_eq

def box27686_17_gram254 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_17_gram254_checked : box27686_17_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram252_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram254_run (by decide +kernel)

def box27686_17_gram252 : Tree 12 := .split 1 0x7031 1 10 (45816331701842) box27686_17_gram253 box27686_17_gram254
private theorem box27686_17_gram252_checked : box27686_17_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram252_run box27686_17_gram252_left_eq box27686_17_gram252_right_eq box27686_17_gram253_checked box27686_17_gram254_checked

private def box27686_17_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram251_right.bind (run row27686Orientation.signs 21 0xa871874171848174849387a19840981081738073914387a143714381847184a7817387a187a3a471a371))).map Grid.toRows)
private def box27686_17_gram255_run0 : Option (Grid 12) := box27686_17_gram255_run0Rows.map Grid.ofRows
private theorem box27686_17_gram255_run0_eq : (box27686_17_gram251_right.bind (run row27686Orientation.signs 21 0xa871874171848174849387a19840981081738073914387a143714381847184a7817387a187a3a471a371)) = box27686_17_gram255_run0 := by decide +kernel

private theorem box27686_17_gram255_run : box27686_17_gram251_right.bind (run row27686Orientation.signs 21 0xa871874171848174849387a19840981081738073914387a143714381847184a7817387a187a3a471a371) = box27686_17_gram255_run0 :=
  box27686_17_gram255_run0_eq

def box27686_17_gram255 : Tree 12 := .close 21 0xa871874171848174849387a19840981081738073914387a143714381847184a7817387a187a3a471a371
private theorem box27686_17_gram255_checked : box27686_17_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram251_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram255_run (by decide +kernel)

def box27686_17_gram251 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram252 box27686_17_gram255
private theorem box27686_17_gram251_checked : box27686_17_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram250_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram251_run box27686_17_gram251_left_eq box27686_17_gram251_right_eq box27686_17_gram252_checked box27686_17_gram255_checked

private theorem box27686_17_gram256_run : box27686_17_gram250_right.bind (run row27686Orientation.signs 0 0x0) = box27686_17_gram250_right :=
  run_from_zero row27686Orientation.signs 0 box27686_17_gram250_right

private def box27686_17_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram250_right 0 0 1 7 (-91901038730147) false).map Grid.toRows)
private def box27686_17_gram256_left : Option (Grid 12) := box27686_17_gram256_leftRows.map Grid.ofRows
private theorem box27686_17_gram256_left_eq : splitChild? row27686Orientation.signs box27686_17_gram250_right 0 0 1 7 (-91901038730147) false = box27686_17_gram256_left := by decide +kernel

private def box27686_17_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram250_right 0 0 1 7 (-91901038730147) true).map Grid.toRows)
private def box27686_17_gram256_right : Option (Grid 12) := box27686_17_gram256_rightRows.map Grid.ofRows
private theorem box27686_17_gram256_right_eq : splitChild? row27686Orientation.signs box27686_17_gram250_right 0 0 1 7 (-91901038730147) true = box27686_17_gram256_right := by decide +kernel

private def box27686_17_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram256_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_17_gram257_run0 : Option (Grid 12) := box27686_17_gram257_run0Rows.map Grid.ofRows
private theorem box27686_17_gram257_run0_eq : (box27686_17_gram256_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_17_gram257_run0 := by decide +kernel

private theorem box27686_17_gram257_run : box27686_17_gram256_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_17_gram257_run0 :=
  box27686_17_gram257_run0_eq

private def box27686_17_gram257_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram257_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram257_left : Option (Grid 12) := box27686_17_gram257_leftRows.map Grid.ofRows
private theorem box27686_17_gram257_left_eq : splitChild? row27686Orientation.signs box27686_17_gram257_run0 0 0 1 10 (45816331701842) false = box27686_17_gram257_left := by decide +kernel

private def box27686_17_gram257_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram257_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram257_right : Option (Grid 12) := box27686_17_gram257_rightRows.map Grid.ofRows
private theorem box27686_17_gram257_right_eq : splitChild? row27686Orientation.signs box27686_17_gram257_run0 0 0 1 10 (45816331701842) true = box27686_17_gram257_right := by decide +kernel

private def box27686_17_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram257_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_17_gram258_run0 : Option (Grid 12) := box27686_17_gram258_run0Rows.map Grid.ofRows
private theorem box27686_17_gram258_run0_eq : (box27686_17_gram257_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_17_gram258_run0 := by decide +kernel

private theorem box27686_17_gram258_run : box27686_17_gram257_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_17_gram258_run0 :=
  box27686_17_gram258_run0_eq

private def box27686_17_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram258_run0 0 0 3 7 (4418503317507) false).map Grid.toRows)
private def box27686_17_gram258_left : Option (Grid 12) := box27686_17_gram258_leftRows.map Grid.ofRows
private theorem box27686_17_gram258_left_eq : splitChild? row27686Orientation.signs box27686_17_gram258_run0 0 0 3 7 (4418503317507) false = box27686_17_gram258_left := by decide +kernel

private def box27686_17_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram258_run0 0 0 3 7 (4418503317507) true).map Grid.toRows)
private def box27686_17_gram258_right : Option (Grid 12) := box27686_17_gram258_rightRows.map Grid.ofRows
private theorem box27686_17_gram258_right_eq : splitChild? row27686Orientation.signs box27686_17_gram258_run0 0 0 3 7 (4418503317507) true = box27686_17_gram258_right := by decide +kernel

private def box27686_17_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram258_left.bind (run row27686Orientation.signs 13 0x987387a1974191809840983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_17_gram259_run0 : Option (Grid 12) := box27686_17_gram259_run0Rows.map Grid.ofRows
private theorem box27686_17_gram259_run0_eq : (box27686_17_gram258_left.bind (run row27686Orientation.signs 13 0x987387a1974191809840983084a78173807387a187a3a3717031)) = box27686_17_gram259_run0 := by decide +kernel

private theorem box27686_17_gram259_run : box27686_17_gram258_left.bind (run row27686Orientation.signs 13 0x987387a1974191809840983084a78173807387a187a3a3717031) = box27686_17_gram259_run0 :=
  box27686_17_gram259_run0_eq

def box27686_17_gram259 : Tree 12 := .close 13 0x987387a1974191809840983084a78173807387a187a3a3717031
private theorem box27686_17_gram259_checked : box27686_17_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram259_run (by decide +kernel)

private def box27686_17_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram258_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_17_gram260_run0 : Option (Grid 12) := box27686_17_gram260_run0Rows.map Grid.ofRows
private theorem box27686_17_gram260_run0_eq : (box27686_17_gram258_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_17_gram260_run0 := by decide +kernel

private theorem box27686_17_gram260_run : box27686_17_gram258_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_17_gram260_run0 :=
  box27686_17_gram260_run0_eq

def box27686_17_gram260 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_17_gram260_checked : box27686_17_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram260_run (by decide +kernel)

def box27686_17_gram258 : Tree 12 := .split 1 0xa471 3 7 (4418503317507) box27686_17_gram259 box27686_17_gram260
private theorem box27686_17_gram258_checked : box27686_17_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram257_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram258_run box27686_17_gram258_left_eq box27686_17_gram258_right_eq box27686_17_gram259_checked box27686_17_gram260_checked

private def box27686_17_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram257_right.bind (run row27686Orientation.signs 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_17_gram261_run0 : Option (Grid 12) := box27686_17_gram261_run0Rows.map Grid.ofRows
private theorem box27686_17_gram261_run0_eq : (box27686_17_gram257_right.bind (run row27686Orientation.signs 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_17_gram261_run0 := by decide +kernel

private theorem box27686_17_gram261_run : box27686_17_gram257_right.bind (run row27686Orientation.signs 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371) = box27686_17_gram261_run0 :=
  box27686_17_gram261_run0_eq

def box27686_17_gram261 : Tree 12 := .close 16 0x87a187418490984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_17_gram261_checked : box27686_17_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram257_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram261_run (by decide +kernel)

def box27686_17_gram257 : Tree 12 := .split 2 0x84717031 1 10 (45816331701842) box27686_17_gram258 box27686_17_gram261
private theorem box27686_17_gram257_checked : box27686_17_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram256_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram257_run box27686_17_gram257_left_eq box27686_17_gram257_right_eq box27686_17_gram258_checked box27686_17_gram261_checked

private def box27686_17_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram256_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_17_gram262_run0 : Option (Grid 12) := box27686_17_gram262_run0Rows.map Grid.ofRows
private theorem box27686_17_gram262_run0_eq : (box27686_17_gram256_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_17_gram262_run0 := by decide +kernel

private theorem box27686_17_gram262_run : box27686_17_gram256_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_17_gram262_run0 :=
  box27686_17_gram262_run0_eq

private def box27686_17_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram262_run0 0 0 1 10 (45816331701842) false).map Grid.toRows)
private def box27686_17_gram262_left : Option (Grid 12) := box27686_17_gram262_leftRows.map Grid.ofRows
private theorem box27686_17_gram262_left_eq : splitChild? row27686Orientation.signs box27686_17_gram262_run0 0 0 1 10 (45816331701842) false = box27686_17_gram262_left := by decide +kernel

private def box27686_17_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram262_run0 0 0 1 10 (45816331701842) true).map Grid.toRows)
private def box27686_17_gram262_right : Option (Grid 12) := box27686_17_gram262_rightRows.map Grid.ofRows
private theorem box27686_17_gram262_right_eq : splitChild? row27686Orientation.signs box27686_17_gram262_run0 0 0 1 10 (45816331701842) true = box27686_17_gram262_right := by decide +kernel

private def box27686_17_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram262_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_17_gram263_run0 : Option (Grid 12) := box27686_17_gram263_run0Rows.map Grid.ofRows
private theorem box27686_17_gram263_run0_eq : (box27686_17_gram262_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471)) = box27686_17_gram263_run0 := by decide +kernel

private theorem box27686_17_gram263_run : box27686_17_gram262_left.bind (run row27686Orientation.signs 12 0x981091749783807387a19840983084a78173807387a1a471) = box27686_17_gram263_run0 :=
  box27686_17_gram263_run0_eq

def box27686_17_gram263 : Tree 12 := .close 12 0x981091749783807387a19840983084a78173807387a1a471
private theorem box27686_17_gram263_checked : box27686_17_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram263_run (by decide +kernel)

private def box27686_17_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram262_right.bind (run row27686Orientation.signs 13 0x97319174978387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_17_gram264_run0 : Option (Grid 12) := box27686_17_gram264_run0Rows.map Grid.ofRows
private theorem box27686_17_gram264_run0_eq : (box27686_17_gram262_right.bind (run row27686Orientation.signs 13 0x97319174978387a1974191809840983084a78173807387a1a471)) = box27686_17_gram264_run0 := by decide +kernel

private theorem box27686_17_gram264_run : box27686_17_gram262_right.bind (run row27686Orientation.signs 13 0x97319174978387a1974191809840983084a78173807387a1a471) = box27686_17_gram264_run0 :=
  box27686_17_gram264_run0_eq

def box27686_17_gram264 : Tree 12 := .close 13 0x97319174978387a1974191809840983084a78173807387a1a471
private theorem box27686_17_gram264_checked : box27686_17_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram262_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram264_run (by decide +kernel)

def box27686_17_gram262 : Tree 12 := .split 2 0x84717031 1 10 (45816331701842) box27686_17_gram263 box27686_17_gram264
private theorem box27686_17_gram262_checked : box27686_17_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram262_run box27686_17_gram262_left_eq box27686_17_gram262_right_eq box27686_17_gram263_checked box27686_17_gram264_checked

def box27686_17_gram256 : Tree 12 := .split 0 0x0 1 7 (-91901038730147) box27686_17_gram257 box27686_17_gram262
private theorem box27686_17_gram256_checked : box27686_17_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram256_run box27686_17_gram256_left_eq box27686_17_gram256_right_eq box27686_17_gram257_checked box27686_17_gram262_checked

def box27686_17_gram250 : Tree 12 := .split 0 0x0 3 7 (-7504690975634) box27686_17_gram251 box27686_17_gram256
theorem box27686_17_gram250_checked : box27686_17_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram249_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram250_run box27686_17_gram250_left_eq box27686_17_gram250_right_eq box27686_17_gram251_checked box27686_17_gram256_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
