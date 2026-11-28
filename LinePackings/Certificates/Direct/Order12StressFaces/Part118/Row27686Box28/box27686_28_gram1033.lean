module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1033_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1032_left.bind (run row27686Orientation.signs 9 0x32109230213032102130321021a791743271))).map Grid.toRows)
private def box27686_28_gram1033_run0 : Option (Grid 12) := box27686_28_gram1033_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1033_run0_eq : (box27686_28_gram1032_left.bind (run row27686Orientation.signs 9 0x32109230213032102130321021a791743271)) = box27686_28_gram1033_run0 := by decide +kernel

private theorem box27686_28_gram1033_run : box27686_28_gram1032_left.bind (run row27686Orientation.signs 9 0x32109230213032102130321021a791743271) = box27686_28_gram1033_run0 :=
  box27686_28_gram1033_run0_eq

private def box27686_28_gram1033_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1033_run0 0 0 1 10 (73869947641292) false).map Grid.toRows)
private def box27686_28_gram1033_left : Option (Grid 12) := box27686_28_gram1033_leftRows.map Grid.ofRows
private theorem box27686_28_gram1033_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1033_run0 0 0 1 10 (73869947641292) false = box27686_28_gram1033_left := by decide +kernel

private def box27686_28_gram1033_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1033_run0 0 0 1 10 (73869947641292) true).map Grid.toRows)
private def box27686_28_gram1033_right : Option (Grid 12) := box27686_28_gram1033_rightRows.map Grid.ofRows
private theorem box27686_28_gram1033_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1033_run0 0 0 1 10 (73869947641292) true = box27686_28_gram1033_right := by decide +kernel

private theorem box27686_28_gram1034_run : box27686_28_gram1033_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1033_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1033_left

private def box27686_28_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1033_left 0 0 3 7 (61675185000036) false).map Grid.toRows)
private def box27686_28_gram1034_left : Option (Grid 12) := box27686_28_gram1034_leftRows.map Grid.ofRows
private theorem box27686_28_gram1034_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1033_left 0 0 3 7 (61675185000036) false = box27686_28_gram1034_left := by decide +kernel

private def box27686_28_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1033_left 0 0 3 7 (61675185000036) true).map Grid.toRows)
private def box27686_28_gram1034_right : Option (Grid 12) := box27686_28_gram1034_rightRows.map Grid.ofRows
private theorem box27686_28_gram1034_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1033_left 0 0 3 7 (61675185000036) true = box27686_28_gram1034_right := by decide +kernel

private def box27686_28_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1034_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram1035_run0 : Option (Grid 12) := box27686_28_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1035_run0_eq : (box27686_28_gram1034_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram1035_run0 := by decide +kernel

private theorem box27686_28_gram1035_run : box27686_28_gram1034_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram1035_run0 :=
  box27686_28_gram1035_run0_eq

private def box27686_28_gram1035_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1035_run0 0 0 1 7 (-147236402463540) false).map Grid.toRows)
private def box27686_28_gram1035_left : Option (Grid 12) := box27686_28_gram1035_leftRows.map Grid.ofRows
private theorem box27686_28_gram1035_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1035_run0 0 0 1 7 (-147236402463540) false = box27686_28_gram1035_left := by decide +kernel

private def box27686_28_gram1035_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1035_run0 0 0 1 7 (-147236402463540) true).map Grid.toRows)
private def box27686_28_gram1035_right : Option (Grid 12) := box27686_28_gram1035_rightRows.map Grid.ofRows
private theorem box27686_28_gram1035_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1035_run0 0 0 1 7 (-147236402463540) true = box27686_28_gram1035_right := by decide +kernel

private def box27686_28_gram1036_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1035_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1036_run0 : Option (Grid 12) := box27686_28_gram1036_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1036_run0_eq : (box27686_28_gram1035_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1036_run0 := by decide +kernel

private theorem box27686_28_gram1036_run : box27686_28_gram1035_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1036_run0 :=
  box27686_28_gram1036_run0_eq

def box27686_28_gram1036 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1036_checked : box27686_28_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1035_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1036_run (by decide +kernel)

private def box27686_28_gram1037_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1035_right.bind (run row27686Orientation.signs 2 0x97417031))).map Grid.toRows)
private def box27686_28_gram1037_run0 : Option (Grid 12) := box27686_28_gram1037_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1037_run0_eq : (box27686_28_gram1035_right.bind (run row27686Orientation.signs 2 0x97417031)) = box27686_28_gram1037_run0 := by decide +kernel

private theorem box27686_28_gram1037_run : box27686_28_gram1035_right.bind (run row27686Orientation.signs 2 0x97417031) = box27686_28_gram1037_run0 :=
  box27686_28_gram1037_run0_eq

private def box27686_28_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1037_run0 0 0 1 10 (51324154950001) false).map Grid.toRows)
private def box27686_28_gram1037_left : Option (Grid 12) := box27686_28_gram1037_leftRows.map Grid.ofRows
private theorem box27686_28_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1037_run0 0 0 1 10 (51324154950001) false = box27686_28_gram1037_left := by decide +kernel

private def box27686_28_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1037_run0 0 0 1 10 (51324154950001) true).map Grid.toRows)
private def box27686_28_gram1037_right : Option (Grid 12) := box27686_28_gram1037_rightRows.map Grid.ofRows
private theorem box27686_28_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1037_run0 0 0 1 10 (51324154950001) true = box27686_28_gram1037_right := by decide +kernel

private def box27686_28_gram1038_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1037_left.bind (run row27686Orientation.signs 14 0x5471637075637653632063756072765275a154a152a1a471a271a251))).map Grid.toRows)
private def box27686_28_gram1038_run0 : Option (Grid 12) := box27686_28_gram1038_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1038_run0_eq : (box27686_28_gram1037_left.bind (run row27686Orientation.signs 14 0x5471637075637653632063756072765275a154a152a1a471a271a251)) = box27686_28_gram1038_run0 := by decide +kernel

private theorem box27686_28_gram1038_run : box27686_28_gram1037_left.bind (run row27686Orientation.signs 14 0x5471637075637653632063756072765275a154a152a1a471a271a251) = box27686_28_gram1038_run0 :=
  box27686_28_gram1038_run0_eq

private def box27686_28_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1038_run0 0 0 3 7 (41315422780824) false).map Grid.toRows)
private def box27686_28_gram1038_left : Option (Grid 12) := box27686_28_gram1038_leftRows.map Grid.ofRows
private theorem box27686_28_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1038_run0 0 0 3 7 (41315422780824) false = box27686_28_gram1038_left := by decide +kernel

private def box27686_28_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1038_run0 0 0 3 7 (41315422780824) true).map Grid.toRows)
private def box27686_28_gram1038_right : Option (Grid 12) := box27686_28_gram1038_rightRows.map Grid.ofRows
private theorem box27686_28_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1038_run0 0 0 3 7 (41315422780824) true = box27686_28_gram1038_right := by decide +kernel

private def box27686_28_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1038_left.bind (run row27686Orientation.signs 31 0x96738273617387a3a341a471437171a561a5a675756363707031437664a571a5607375637653a65164516370974061a5a675637561736073756376537031))).map Grid.toRows)
private def box27686_28_gram1039_run0 : Option (Grid 12) := box27686_28_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1039_run0_eq : (box27686_28_gram1038_left.bind (run row27686Orientation.signs 31 0x96738273617387a3a341a471437171a561a5a675756363707031437664a571a5607375637653a65164516370974061a5a675637561736073756376537031)) = box27686_28_gram1039_run0 := by decide +kernel

private theorem box27686_28_gram1039_run : box27686_28_gram1038_left.bind (run row27686Orientation.signs 31 0x96738273617387a3a341a471437171a561a5a675756363707031437664a571a5607375637653a65164516370974061a5a675637561736073756376537031) = box27686_28_gram1039_run0 :=
  box27686_28_gram1039_run0_eq

private def box27686_28_gram1039_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1039_run0 0 0 1 7 (-130779902169090) false).map Grid.toRows)
private def box27686_28_gram1039_left : Option (Grid 12) := box27686_28_gram1039_leftRows.map Grid.ofRows
private theorem box27686_28_gram1039_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1039_run0 0 0 1 7 (-130779902169090) false = box27686_28_gram1039_left := by decide +kernel

private def box27686_28_gram1039_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1039_run0 0 0 1 7 (-130779902169090) true).map Grid.toRows)
private def box27686_28_gram1039_right : Option (Grid 12) := box27686_28_gram1039_rightRows.map Grid.ofRows
private theorem box27686_28_gram1039_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1039_run0 0 0 1 7 (-130779902169090) true = box27686_28_gram1039_right := by decide +kernel

private def box27686_28_gram1040_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1039_left.bind (run row27686Orientation.signs 27 0xa84184a08490984084a5a175a05484938073986385a25072873286a175a182a152a1a671a471547163714371a2713271a071a6517031))).map Grid.toRows)
private def box27686_28_gram1040_run0 : Option (Grid 12) := box27686_28_gram1040_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1040_run0_eq : (box27686_28_gram1039_left.bind (run row27686Orientation.signs 27 0xa84184a08490984084a5a175a05484938073986385a25072873286a175a182a152a1a671a471547163714371a2713271a071a6517031)) = box27686_28_gram1040_run0 := by decide +kernel

private theorem box27686_28_gram1040_run : box27686_28_gram1039_left.bind (run row27686Orientation.signs 27 0xa84184a08490984084a5a175a05484938073986385a25072873286a175a182a152a1a671a471547163714371a2713271a071a6517031) = box27686_28_gram1040_run0 :=
  box27686_28_gram1040_run0_eq

def box27686_28_gram1040 : Tree 12 := .close 27 0xa84184a08490984084a5a175a05484938073986385a25072873286a175a182a152a1a671a471547163714371a2713271a071a6517031
private theorem box27686_28_gram1040_checked : box27686_28_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1039_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1040_run (by decide +kernel)

private def box27686_28_gram1041_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1039_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a37170314031))).map Grid.toRows)
private def box27686_28_gram1041_run0 : Option (Grid 12) := box27686_28_gram1041_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1041_run0_eq : (box27686_28_gram1039_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a37170314031)) = box27686_28_gram1041_run0 := by decide +kernel

private theorem box27686_28_gram1041_run : box27686_28_gram1039_right.bind (run row27686Orientation.signs 9 0x90839873807387a1974087a3a37170314031) = box27686_28_gram1041_run0 :=
  box27686_28_gram1041_run0_eq

def box27686_28_gram1041 : Tree 12 := .close 9 0x90839873807387a1974087a3a37170314031
private theorem box27686_28_gram1041_checked : box27686_28_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1039_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1041_run (by decide +kernel)

def box27686_28_gram1039 : Tree 12 := .split 31 0x96738273617387a3a341a471437171a561a5a675756363707031437664a571a5607375637653a65164516370974061a5a675637561736073756376537031 1 7 (-130779902169090) box27686_28_gram1040 box27686_28_gram1041
private theorem box27686_28_gram1039_checked : box27686_28_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1038_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1039_run box27686_28_gram1039_left_eq box27686_28_gram1039_right_eq box27686_28_gram1040_checked box27686_28_gram1041_checked

private def box27686_28_gram1042_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1038_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a2514051954187319231703150318521532150212130321071a595736173756386a152a1823021306320321061a5a6756375617321736073756332717031))).map Grid.toRows)
private def box27686_28_gram1042_run0 : Option (Grid 12) := box27686_28_gram1042_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1042_run0_eq : (box27686_28_gram1038_right.bind (run row27686Orientation.signs 32 0x9074978387a2985282a152a1a2718261a2514051954187319231703150318521532150212130321071a595736173756386a152a1823021306320321061a5a6756375617321736073756332717031)) = box27686_28_gram1042_run0 := by decide +kernel

private def box27686_28_gram1042_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1042_run0.bind (run row27686Orientation.signs 7 0x9074978387a2985282a152a1a271))).map Grid.toRows)
private def box27686_28_gram1042_run32 : Option (Grid 12) := box27686_28_gram1042_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1042_run32_eq : (box27686_28_gram1042_run0.bind (run row27686Orientation.signs 7 0x9074978387a2985282a152a1a271)) = box27686_28_gram1042_run32 := by decide +kernel

private theorem box27686_28_gram1042_run : box27686_28_gram1038_right.bind (run row27686Orientation.signs 39 0x9074978387a2985282a152a1a2718261a2514051954187319231703150318521532150212130321071a595736173756386a152a1823021306320321061a5a6756375617321736073756332717031) = box27686_28_gram1042_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x9074978387a2985282a152a1a2718261a2514051954187319231703150318521532150212130321071a595736173756386a152a1823021306320321061a5a6756375617321736073756332717031 box27686_28_gram1042_run0_eq (box27686_28_gram1042_run32_eq)

def box27686_28_gram1042 : Tree 12 := .close 39 0x9074978387a2985282a152a1a2718261a2514051954187319231703150318521532150212130321071a595736173756386a152a1823021306320321061a5a6756375617321736073756332717031
private theorem box27686_28_gram1042_checked : box27686_28_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1038_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1042_run (by decide +kernel)

def box27686_28_gram1038 : Tree 12 := .split 14 0x5471637075637653632063756072765275a154a152a1a471a271a251 3 7 (41315422780824) box27686_28_gram1039 box27686_28_gram1042
private theorem box27686_28_gram1038_checked : box27686_28_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1037_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1038_run box27686_28_gram1038_left_eq box27686_28_gram1038_right_eq box27686_28_gram1039_checked box27686_28_gram1042_checked

private theorem box27686_28_gram1043_run : box27686_28_gram1037_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1037_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1037_right

private def box27686_28_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1037_right 0 0 3 7 (41315422780824) false).map Grid.toRows)
private def box27686_28_gram1043_left : Option (Grid 12) := box27686_28_gram1043_leftRows.map Grid.ofRows
private theorem box27686_28_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1037_right 0 0 3 7 (41315422780824) false = box27686_28_gram1043_left := by decide +kernel

private def box27686_28_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1037_right 0 0 3 7 (41315422780824) true).map Grid.toRows)
private def box27686_28_gram1043_right : Option (Grid 12) := box27686_28_gram1043_rightRows.map Grid.ofRows
private theorem box27686_28_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1037_right 0 0 3 7 (41315422780824) true = box27686_28_gram1043_right := by decide +kernel

private def box27686_28_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1043_left.bind (run row27686Orientation.signs 2 0x43707031))).map Grid.toRows)
private def box27686_28_gram1044_run0 : Option (Grid 12) := box27686_28_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1044_run0_eq : (box27686_28_gram1043_left.bind (run row27686Orientation.signs 2 0x43707031)) = box27686_28_gram1044_run0 := by decide +kernel

private theorem box27686_28_gram1044_run : box27686_28_gram1043_left.bind (run row27686Orientation.signs 2 0x43707031) = box27686_28_gram1044_run0 :=
  box27686_28_gram1044_run0_eq

private def box27686_28_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1044_run0 0 0 1 7 (-132442163032247) false).map Grid.toRows)
private def box27686_28_gram1044_left : Option (Grid 12) := box27686_28_gram1044_leftRows.map Grid.ofRows
private theorem box27686_28_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1044_run0 0 0 1 7 (-132442163032247) false = box27686_28_gram1044_left := by decide +kernel

private def box27686_28_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1044_run0 0 0 1 7 (-132442163032247) true).map Grid.toRows)
private def box27686_28_gram1044_right : Option (Grid 12) := box27686_28_gram1044_rightRows.map Grid.ofRows
private theorem box27686_28_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1044_run0 0 0 1 7 (-132442163032247) true = box27686_28_gram1044_right := by decide +kernel

private def box27686_28_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1044_left.bind (run row27686Orientation.signs 20 0xa094a983a073a34140319870974087a380a3a07390734371a941a341403143709740a47143717031))).map Grid.toRows)
private def box27686_28_gram1045_run0 : Option (Grid 12) := box27686_28_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1045_run0_eq : (box27686_28_gram1044_left.bind (run row27686Orientation.signs 20 0xa094a983a073a34140319870974087a380a3a07390734371a941a341403143709740a47143717031)) = box27686_28_gram1045_run0 := by decide +kernel

private theorem box27686_28_gram1045_run : box27686_28_gram1044_left.bind (run row27686Orientation.signs 20 0xa094a983a073a34140319870974087a380a3a07390734371a941a341403143709740a47143717031) = box27686_28_gram1045_run0 :=
  box27686_28_gram1045_run0_eq

def box27686_28_gram1045 : Tree 12 := .close 20 0xa094a983a073a34140319870974087a380a3a07390734371a941a341403143709740a47143717031
private theorem box27686_28_gram1045_checked : box27686_28_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1044_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1045_run (by decide +kernel)

private def box27686_28_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1044_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371))).map Grid.toRows)
private def box27686_28_gram1046_run0 : Option (Grid 12) := box27686_28_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1046_run0_eq : (box27686_28_gram1044_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371)) = box27686_28_gram1046_run0 := by decide +kernel

private theorem box27686_28_gram1046_run : box27686_28_gram1044_right.bind (run row27686Orientation.signs 9 0x987387a19870974087a3a3414031a4714371) = box27686_28_gram1046_run0 :=
  box27686_28_gram1046_run0_eq

def box27686_28_gram1046 : Tree 12 := .close 9 0x987387a19870974087a3a3414031a4714371
private theorem box27686_28_gram1046_checked : box27686_28_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1046_run (by decide +kernel)

def box27686_28_gram1044 : Tree 12 := .split 2 0x43707031 1 7 (-132442163032247) box27686_28_gram1045 box27686_28_gram1046
private theorem box27686_28_gram1044_checked : box27686_28_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1043_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1044_run box27686_28_gram1044_left_eq box27686_28_gram1044_right_eq box27686_28_gram1045_checked box27686_28_gram1046_checked

private def box27686_28_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1043_right.bind (run row27686Orientation.signs 8 0x2130321042a1a471a251213091733271))).map Grid.toRows)
private def box27686_28_gram1047_run0 : Option (Grid 12) := box27686_28_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1047_run0_eq : (box27686_28_gram1043_right.bind (run row27686Orientation.signs 8 0x2130321042a1a471a251213091733271)) = box27686_28_gram1047_run0 := by decide +kernel

private theorem box27686_28_gram1047_run : box27686_28_gram1043_right.bind (run row27686Orientation.signs 8 0x2130321042a1a471a251213091733271) = box27686_28_gram1047_run0 :=
  box27686_28_gram1047_run0_eq

private def box27686_28_gram1047_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1047_run0 0 0 1 7 (-131623982314492) false).map Grid.toRows)
private def box27686_28_gram1047_left : Option (Grid 12) := box27686_28_gram1047_leftRows.map Grid.ofRows
private theorem box27686_28_gram1047_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1047_run0 0 0 1 7 (-131623982314492) false = box27686_28_gram1047_left := by decide +kernel

private def box27686_28_gram1047_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1047_run0 0 0 1 7 (-131623982314492) true).map Grid.toRows)
private def box27686_28_gram1047_right : Option (Grid 12) := box27686_28_gram1047_rightRows.map Grid.ofRows
private theorem box27686_28_gram1047_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1047_run0 0 0 1 7 (-131623982314492) true = box27686_28_gram1047_right := by decide +kernel

private def box27686_28_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1047_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1048_run0 : Option (Grid 12) := box27686_28_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1048_run0_eq : (box27686_28_gram1047_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1048_run0 := by decide +kernel

private theorem box27686_28_gram1048_run : box27686_28_gram1047_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1048_run0 :=
  box27686_28_gram1048_run0_eq

def box27686_28_gram1048 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1048_checked : box27686_28_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1047_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1048_run (by decide +kernel)

private def box27686_28_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1047_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031))).map Grid.toRows)
private def box27686_28_gram1049_run0 : Option (Grid 12) := box27686_28_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1049_run0_eq : (box27686_28_gram1047_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031)) = box27686_28_gram1049_run0 := by decide +kernel

private theorem box27686_28_gram1049_run : box27686_28_gram1047_right.bind (run row27686Orientation.signs 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031) = box27686_28_gram1049_run0 :=
  box27686_28_gram1049_run0_eq

def box27686_28_gram1049 : Tree 12 := .close 14 0x987387a19871974087a3a3414031a3214372a4714371a27142717031
private theorem box27686_28_gram1049_checked : box27686_28_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1047_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1049_run (by decide +kernel)

def box27686_28_gram1047 : Tree 12 := .split 8 0x2130321042a1a471a251213091733271 1 7 (-131623982314492) box27686_28_gram1048 box27686_28_gram1049
private theorem box27686_28_gram1047_checked : box27686_28_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1043_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1047_run box27686_28_gram1047_left_eq box27686_28_gram1047_right_eq box27686_28_gram1048_checked box27686_28_gram1049_checked

def box27686_28_gram1043 : Tree 12 := .split 0 0x0 3 7 (41315422780824) box27686_28_gram1044 box27686_28_gram1047
private theorem box27686_28_gram1043_checked : box27686_28_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1037_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1043_run box27686_28_gram1043_left_eq box27686_28_gram1043_right_eq box27686_28_gram1044_checked box27686_28_gram1047_checked

def box27686_28_gram1037 : Tree 12 := .split 2 0x97417031 1 10 (51324154950001) box27686_28_gram1038 box27686_28_gram1043
private theorem box27686_28_gram1037_checked : box27686_28_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1035_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1037_run box27686_28_gram1037_left_eq box27686_28_gram1037_right_eq box27686_28_gram1038_checked box27686_28_gram1043_checked

def box27686_28_gram1035 : Tree 12 := .split 1 0x9173 1 7 (-147236402463540) box27686_28_gram1036 box27686_28_gram1037
private theorem box27686_28_gram1035_checked : box27686_28_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1034_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1035_run box27686_28_gram1035_left_eq box27686_28_gram1035_right_eq box27686_28_gram1036_checked box27686_28_gram1037_checked

private def box27686_28_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1034_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_28_gram1050_run0 : Option (Grid 12) := box27686_28_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1050_run0_eq : (box27686_28_gram1034_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_28_gram1050_run0 := by decide +kernel

private theorem box27686_28_gram1050_run : box27686_28_gram1034_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_28_gram1050_run0 :=
  box27686_28_gram1050_run0_eq

def box27686_28_gram1050 : Tree 12 := .close 3 0x321021733271
private theorem box27686_28_gram1050_checked : box27686_28_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1034_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1050_run (by decide +kernel)

def box27686_28_gram1034 : Tree 12 := .split 0 0x0 3 7 (61675185000036) box27686_28_gram1035 box27686_28_gram1050
private theorem box27686_28_gram1034_checked : box27686_28_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1033_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1034_run box27686_28_gram1034_left_eq box27686_28_gram1034_right_eq box27686_28_gram1035_checked box27686_28_gram1050_checked

private theorem box27686_28_gram1051_run : box27686_28_gram1033_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1033_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1033_right

private def box27686_28_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1033_right 0 0 3 7 (61675185000036) false).map Grid.toRows)
private def box27686_28_gram1051_left : Option (Grid 12) := box27686_28_gram1051_leftRows.map Grid.ofRows
private theorem box27686_28_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1033_right 0 0 3 7 (61675185000036) false = box27686_28_gram1051_left := by decide +kernel

private def box27686_28_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1033_right 0 0 3 7 (61675185000036) true).map Grid.toRows)
private def box27686_28_gram1051_right : Option (Grid 12) := box27686_28_gram1051_rightRows.map Grid.ofRows
private theorem box27686_28_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1033_right 0 0 3 7 (61675185000036) true = box27686_28_gram1051_right := by decide +kernel

private def box27686_28_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1051_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_28_gram1052_run0 : Option (Grid 12) := box27686_28_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1052_run0_eq : (box27686_28_gram1051_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_28_gram1052_run0 := by decide +kernel

private theorem box27686_28_gram1052_run : box27686_28_gram1051_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_28_gram1052_run0 :=
  box27686_28_gram1052_run0_eq

private def box27686_28_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1052_run0 0 0 1 7 (-147236402463540) false).map Grid.toRows)
private def box27686_28_gram1052_left : Option (Grid 12) := box27686_28_gram1052_leftRows.map Grid.ofRows
private theorem box27686_28_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1052_run0 0 0 1 7 (-147236402463540) false = box27686_28_gram1052_left := by decide +kernel

private def box27686_28_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1052_run0 0 0 1 7 (-147236402463540) true).map Grid.toRows)
private def box27686_28_gram1052_right : Option (Grid 12) := box27686_28_gram1052_rightRows.map Grid.ofRows
private theorem box27686_28_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1052_run0 0 0 1 7 (-147236402463540) true = box27686_28_gram1052_right := by decide +kernel

private def box27686_28_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1052_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1053_run0 : Option (Grid 12) := box27686_28_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1053_run0_eq : (box27686_28_gram1052_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1053_run0 := by decide +kernel

private theorem box27686_28_gram1053_run : box27686_28_gram1052_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1053_run0 :=
  box27686_28_gram1053_run0_eq

def box27686_28_gram1053 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1053_checked : box27686_28_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1052_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1053_run (by decide +kernel)

private def box27686_28_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1052_right.bind (run row27686Orientation.signs 1 0x9741))).map Grid.toRows)
private def box27686_28_gram1054_run0 : Option (Grid 12) := box27686_28_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1054_run0_eq : (box27686_28_gram1052_right.bind (run row27686Orientation.signs 1 0x9741)) = box27686_28_gram1054_run0 := by decide +kernel

private theorem box27686_28_gram1054_run : box27686_28_gram1052_right.bind (run row27686Orientation.signs 1 0x9741) = box27686_28_gram1054_run0 :=
  box27686_28_gram1054_run0_eq

private def box27686_28_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1054_run0 0 0 1 10 (96415740332583) false).map Grid.toRows)
private def box27686_28_gram1054_left : Option (Grid 12) := box27686_28_gram1054_leftRows.map Grid.ofRows
private theorem box27686_28_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1054_run0 0 0 1 10 (96415740332583) false = box27686_28_gram1054_left := by decide +kernel

private def box27686_28_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1054_run0 0 0 1 10 (96415740332583) true).map Grid.toRows)
private def box27686_28_gram1054_right : Option (Grid 12) := box27686_28_gram1054_rightRows.map Grid.ofRows
private theorem box27686_28_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1054_run0 0 0 1 10 (96415740332583) true = box27686_28_gram1054_right := by decide +kernel

private def box27686_28_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1054_left.bind (run row27686Orientation.signs 4 0x4351504154a1a471))).map Grid.toRows)
private def box27686_28_gram1055_run0 : Option (Grid 12) := box27686_28_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1055_run0_eq : (box27686_28_gram1054_left.bind (run row27686Orientation.signs 4 0x4351504154a1a471)) = box27686_28_gram1055_run0 := by decide +kernel

private theorem box27686_28_gram1055_run : box27686_28_gram1054_left.bind (run row27686Orientation.signs 4 0x4351504154a1a471) = box27686_28_gram1055_run0 :=
  box27686_28_gram1055_run0_eq

private def box27686_28_gram1055_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1055_run0 0 0 3 7 (41315422780824) false).map Grid.toRows)
private def box27686_28_gram1055_left : Option (Grid 12) := box27686_28_gram1055_leftRows.map Grid.ofRows
private theorem box27686_28_gram1055_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1055_run0 0 0 3 7 (41315422780824) false = box27686_28_gram1055_left := by decide +kernel

private def box27686_28_gram1055_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1055_run0 0 0 3 7 (41315422780824) true).map Grid.toRows)
private def box27686_28_gram1055_right : Option (Grid 12) := box27686_28_gram1055_rightRows.map Grid.ofRows
private theorem box27686_28_gram1055_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1055_run0 0 0 3 7 (41315422780824) true = box27686_28_gram1055_right := by decide +kernel

private theorem box27686_28_gram1056_run : box27686_28_gram1055_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram1055_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram1055_left

private def box27686_28_gram1056_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1055_left 0 0 1 7 (-132442163032247) false).map Grid.toRows)
private def box27686_28_gram1056_left : Option (Grid 12) := box27686_28_gram1056_leftRows.map Grid.ofRows
private theorem box27686_28_gram1056_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1055_left 0 0 1 7 (-132442163032247) false = box27686_28_gram1056_left := by decide +kernel

private def box27686_28_gram1056_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1055_left 0 0 1 7 (-132442163032247) true).map Grid.toRows)
private def box27686_28_gram1056_right : Option (Grid 12) := box27686_28_gram1056_rightRows.map Grid.ofRows
private theorem box27686_28_gram1056_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1055_left 0 0 1 7 (-132442163032247) true = box27686_28_gram1056_right := by decide +kernel

private def box27686_28_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1056_left.bind (run row27686Orientation.signs 24 0xa9839873a3219870a940321087a380a3a273a0739073a271a051a941a34140319740213032102173a471437132717031))).map Grid.toRows)
private def box27686_28_gram1057_run0 : Option (Grid 12) := box27686_28_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1057_run0_eq : (box27686_28_gram1056_left.bind (run row27686Orientation.signs 24 0xa9839873a3219870a940321087a380a3a273a0739073a271a051a941a34140319740213032102173a471437132717031)) = box27686_28_gram1057_run0 := by decide +kernel

private theorem box27686_28_gram1057_run : box27686_28_gram1056_left.bind (run row27686Orientation.signs 24 0xa9839873a3219870a940321087a380a3a273a0739073a271a051a941a34140319740213032102173a471437132717031) = box27686_28_gram1057_run0 :=
  box27686_28_gram1057_run0_eq

def box27686_28_gram1057 : Tree 12 := .close 24 0xa9839873a3219870a940321087a380a3a273a0739073a271a051a941a34140319740213032102173a471437132717031
private theorem box27686_28_gram1057_checked : box27686_28_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1056_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1057_run (by decide +kernel)

private def box27686_28_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1056_right.bind (run row27686Orientation.signs 11 0x978387a19870974087a380a3a073a341403143717031))).map Grid.toRows)
private def box27686_28_gram1058_run0 : Option (Grid 12) := box27686_28_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1058_run0_eq : (box27686_28_gram1056_right.bind (run row27686Orientation.signs 11 0x978387a19870974087a380a3a073a341403143717031)) = box27686_28_gram1058_run0 := by decide +kernel

private theorem box27686_28_gram1058_run : box27686_28_gram1056_right.bind (run row27686Orientation.signs 11 0x978387a19870974087a380a3a073a341403143717031) = box27686_28_gram1058_run0 :=
  box27686_28_gram1058_run0_eq

def box27686_28_gram1058 : Tree 12 := .close 11 0x978387a19870974087a380a3a073a341403143717031
private theorem box27686_28_gram1058_checked : box27686_28_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1056_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1058_run (by decide +kernel)

def box27686_28_gram1056 : Tree 12 := .split 0 0x0 1 7 (-132442163032247) box27686_28_gram1057 box27686_28_gram1058
private theorem box27686_28_gram1056_checked : box27686_28_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1055_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1056_run box27686_28_gram1056_left_eq box27686_28_gram1056_right_eq box27686_28_gram1057_checked box27686_28_gram1058_checked

private def box27686_28_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1055_right.bind (run row27686Orientation.signs 32 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a34170314031a321a273a2714351a941a341a32121303210a273713254a1a4714371a271a341213032107132213032102130321021303210a05121303210917321733271))).map Grid.toRows)
private def box27686_28_gram1059_run0 : Option (Grid 12) := box27686_28_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1059_run0_eq : (box27686_28_gram1055_right.bind (run row27686Orientation.signs 32 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a34170314031a321a273a2714351a941a341a32121303210a273713254a1a4714371a271a341213032107132213032102130321021303210a05121303210917321733271)) = box27686_28_gram1059_run0 := by decide +kernel

private def box27686_28_gram1059_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1059_run0.bind (run row27686Orientation.signs 20 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a3417031))).map Grid.toRows)
private def box27686_28_gram1059_run32 : Option (Grid 12) := box27686_28_gram1059_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1059_run32_eq : (box27686_28_gram1059_run0.bind (run row27686Orientation.signs 20 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a3417031)) = box27686_28_gram1059_run32 := by decide +kernel

private theorem box27686_28_gram1059_run : box27686_28_gram1055_right.bind (run row27686Orientation.signs 52 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a34170314031a321a273a2714351a941a341a32121303210a273713254a1a4714371a271a341213032107132213032102130321021303210a05121303210917321733271) = box27686_28_gram1059_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a34170314031a321a273a2714351a941a341a32121303210a273713254a1a4714371a271a341213032107132213032102130321021303210a05121303210917321733271 box27686_28_gram1059_run0_eq (box27686_28_gram1059_run32_eq)

def box27686_28_gram1059 : Tree 12 := .close 52 0x9074978387a18193872198a09870a9838073873282a198709740a2738273a073807387a3a34170314031a321a273a2714351a941a341a32121303210a273713254a1a4714371a271a341213032107132213032102130321021303210a05121303210917321733271
private theorem box27686_28_gram1059_checked : box27686_28_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1055_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1059_run (by decide +kernel)

def box27686_28_gram1055 : Tree 12 := .split 4 0x4351504154a1a471 3 7 (41315422780824) box27686_28_gram1056 box27686_28_gram1059
private theorem box27686_28_gram1055_checked : box27686_28_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1054_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1055_run box27686_28_gram1055_left_eq box27686_28_gram1055_right_eq box27686_28_gram1056_checked box27686_28_gram1059_checked

private def box27686_28_gram1060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1054_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941))).map Grid.toRows)
private def box27686_28_gram1060_run0 : Option (Grid 12) := box27686_28_gram1060_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1060_run0_eq : (box27686_28_gram1054_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941)) = box27686_28_gram1060_run0 := by decide +kernel

private theorem box27686_28_gram1060_run : box27686_28_gram1054_right.bind (run row27686Orientation.signs 5 0x435175a154a1a471a941) = box27686_28_gram1060_run0 :=
  box27686_28_gram1060_run0_eq

private def box27686_28_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1060_run0 0 0 3 7 (41315422780824) false).map Grid.toRows)
private def box27686_28_gram1060_left : Option (Grid 12) := box27686_28_gram1060_leftRows.map Grid.ofRows
private theorem box27686_28_gram1060_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1060_run0 0 0 3 7 (41315422780824) false = box27686_28_gram1060_left := by decide +kernel

private def box27686_28_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1060_run0 0 0 3 7 (41315422780824) true).map Grid.toRows)
private def box27686_28_gram1060_right : Option (Grid 12) := box27686_28_gram1060_rightRows.map Grid.ofRows
private theorem box27686_28_gram1060_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1060_run0 0 0 3 7 (41315422780824) true = box27686_28_gram1060_right := by decide +kernel

private def box27686_28_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1060_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031))).map Grid.toRows)
private def box27686_28_gram1061_run0 : Option (Grid 12) := box27686_28_gram1061_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1061_run0_eq : (box27686_28_gram1060_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031)) = box27686_28_gram1061_run0 := by decide +kernel

private theorem box27686_28_gram1061_run : box27686_28_gram1060_left.bind (run row27686Orientation.signs 6 0xa051a3414031507343717031) = box27686_28_gram1061_run0 :=
  box27686_28_gram1061_run0_eq

private def box27686_28_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1061_run0 0 0 1 7 (-132442163032247) false).map Grid.toRows)
private def box27686_28_gram1061_left : Option (Grid 12) := box27686_28_gram1061_leftRows.map Grid.ofRows
private theorem box27686_28_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1061_run0 0 0 1 7 (-132442163032247) false = box27686_28_gram1061_left := by decide +kernel

private def box27686_28_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1061_run0 0 0 1 7 (-132442163032247) true).map Grid.toRows)
private def box27686_28_gram1061_right : Option (Grid 12) := box27686_28_gram1061_rightRows.map Grid.ofRows
private theorem box27686_28_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1061_run0 0 0 1 7 (-132442163032247) true = box27686_28_gram1061_right := by decide +kernel

private def box27686_28_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1061_left.bind (run row27686Orientation.signs 32 0x9721974092309130321040a990a4a9839073a3219870a94097402130321087a380a3a2739273a0739073a271a34192314031a321974021303210a2732173a4714371a27132717031))).map Grid.toRows)
private def box27686_28_gram1062_run0 : Option (Grid 12) := box27686_28_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1062_run0_eq : (box27686_28_gram1061_left.bind (run row27686Orientation.signs 32 0x9721974092309130321040a990a4a9839073a3219870a94097402130321087a380a3a2739273a0739073a271a34192314031a321974021303210a2732173a4714371a27132717031)) = box27686_28_gram1062_run0 := by decide +kernel

private def box27686_28_gram1062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1062_run0.bind (run row27686Orientation.signs 4 0x9721974092309130))).map Grid.toRows)
private def box27686_28_gram1062_run32 : Option (Grid 12) := box27686_28_gram1062_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1062_run32_eq : (box27686_28_gram1062_run0.bind (run row27686Orientation.signs 4 0x9721974092309130)) = box27686_28_gram1062_run32 := by decide +kernel

private theorem box27686_28_gram1062_run : box27686_28_gram1061_left.bind (run row27686Orientation.signs 36 0x9721974092309130321040a990a4a9839073a3219870a94097402130321087a380a3a2739273a0739073a271a34192314031a321974021303210a2732173a4714371a27132717031) = box27686_28_gram1062_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x9721974092309130321040a990a4a9839073a3219870a94097402130321087a380a3a2739273a0739073a271a34192314031a321974021303210a2732173a4714371a27132717031 box27686_28_gram1062_run0_eq (box27686_28_gram1062_run32_eq)

def box27686_28_gram1062 : Tree 12 := .close 36 0x9721974092309130321040a990a4a9839073a3219870a94097402130321087a380a3a2739273a0739073a271a34192314031a321974021303210a2732173a4714371a27132717031
private theorem box27686_28_gram1062_checked : box27686_28_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1061_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1062_run (by decide +kernel)

private def box27686_28_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1061_right.bind (run row27686Orientation.signs 12 0xa094a9839870a94087a380a3a073a3419740a47143717031))).map Grid.toRows)
private def box27686_28_gram1063_run0 : Option (Grid 12) := box27686_28_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1063_run0_eq : (box27686_28_gram1061_right.bind (run row27686Orientation.signs 12 0xa094a9839870a94087a380a3a073a3419740a47143717031)) = box27686_28_gram1063_run0 := by decide +kernel

private theorem box27686_28_gram1063_run : box27686_28_gram1061_right.bind (run row27686Orientation.signs 12 0xa094a9839870a94087a380a3a073a3419740a47143717031) = box27686_28_gram1063_run0 :=
  box27686_28_gram1063_run0_eq

def box27686_28_gram1063 : Tree 12 := .close 12 0xa094a9839870a94087a380a3a073a3419740a47143717031
private theorem box27686_28_gram1063_checked : box27686_28_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1061_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1063_run (by decide +kernel)

def box27686_28_gram1061 : Tree 12 := .split 6 0xa051a3414031507343717031 1 7 (-132442163032247) box27686_28_gram1062 box27686_28_gram1063
private theorem box27686_28_gram1061_checked : box27686_28_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1060_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1061_run box27686_28_gram1061_left_eq box27686_28_gram1061_right_eq box27686_28_gram1062_checked box27686_28_gram1063_checked

private def box27686_28_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1060_right.bind (run row27686Orientation.signs 32 0x87a3a27354a1a4714351a341a32121303210a2737132703254a1a471a271a341a32121303210a2737132a3212130321021303210a273a051a32121305073437132717031))).map Grid.toRows)
private def box27686_28_gram1064_run0 : Option (Grid 12) := box27686_28_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1064_run0_eq : (box27686_28_gram1060_right.bind (run row27686Orientation.signs 32 0x87a3a27354a1a4714351a341a32121303210a2737132703254a1a471a271a341a32121303210a2737132a3212130321021303210a273a051a32121305073437132717031)) = box27686_28_gram1064_run0 := by decide +kernel

private def box27686_28_gram1064_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1064_run0.bind (run row27686Orientation.signs 2 0x87a3a273))).map Grid.toRows)
private def box27686_28_gram1064_run32 : Option (Grid 12) := box27686_28_gram1064_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1064_run32_eq : (box27686_28_gram1064_run0.bind (run row27686Orientation.signs 2 0x87a3a273)) = box27686_28_gram1064_run32 := by decide +kernel

private theorem box27686_28_gram1064_run : box27686_28_gram1060_right.bind (run row27686Orientation.signs 34 0x87a3a27354a1a4714351a341a32121303210a2737132703254a1a471a271a341a32121303210a2737132a3212130321021303210a273a051a32121305073437132717031) = box27686_28_gram1064_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x87a3a27354a1a4714351a341a32121303210a2737132703254a1a471a271a341a32121303210a2737132a3212130321021303210a273a051a32121305073437132717031 box27686_28_gram1064_run0_eq (box27686_28_gram1064_run32_eq)

private def box27686_28_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1064_run32 0 0 1 7 (-131623982314492) false).map Grid.toRows)
private def box27686_28_gram1064_left : Option (Grid 12) := box27686_28_gram1064_leftRows.map Grid.ofRows
private theorem box27686_28_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1064_run32 0 0 1 7 (-131623982314492) false = box27686_28_gram1064_left := by decide +kernel

private def box27686_28_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1064_run32 0 0 1 7 (-131623982314492) true).map Grid.toRows)
private def box27686_28_gram1064_right : Option (Grid 12) := box27686_28_gram1064_rightRows.map Grid.ofRows
private theorem box27686_28_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1064_run32 0 0 1 7 (-131623982314492) true = box27686_28_gram1064_right := by decide +kernel

private def box27686_28_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1064_left.bind (run row27686Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27686_28_gram1065_run0 : Option (Grid 12) := box27686_28_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1065_run0_eq : (box27686_28_gram1064_left.bind (run row27686Orientation.signs 1 0x3271)) = box27686_28_gram1065_run0 := by decide +kernel

private theorem box27686_28_gram1065_run : box27686_28_gram1064_left.bind (run row27686Orientation.signs 1 0x3271) = box27686_28_gram1065_run0 :=
  box27686_28_gram1065_run0_eq

def box27686_28_gram1065 : Tree 12 := .close 1 0x3271
private theorem box27686_28_gram1065_checked : box27686_28_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1064_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1065_run (by decide +kernel)

private def box27686_28_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1064_right.bind (run row27686Orientation.signs 32 0x90a890a4a094a9838073a34198a087a0a490a940a983a07380734351a3414031a3219870974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a2714351a34187317031a321))).map Grid.toRows)
private def box27686_28_gram1066_run0 : Option (Grid 12) := box27686_28_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1066_run0_eq : (box27686_28_gram1064_right.bind (run row27686Orientation.signs 32 0x90a890a4a094a9838073a34198a087a0a490a940a983a07380734351a3414031a3219870974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a2714351a34187317031a321)) = box27686_28_gram1066_run0 := by decide +kernel

private def box27686_28_gram1066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1066_run0.bind (run row27686Orientation.signs 9 0x90a890a4a094a9838073a34198a087a0a490))).map Grid.toRows)
private def box27686_28_gram1066_run32 : Option (Grid 12) := box27686_28_gram1066_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1066_run32_eq : (box27686_28_gram1066_run0.bind (run row27686Orientation.signs 9 0x90a890a4a094a9838073a34198a087a0a490)) = box27686_28_gram1066_run32 := by decide +kernel

private theorem box27686_28_gram1066_run : box27686_28_gram1064_right.bind (run row27686Orientation.signs 41 0x90a890a4a094a9838073a34198a087a0a490a940a983a07380734351a3414031a3219870974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a2714351a34187317031a321) = box27686_28_gram1066_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x90a890a4a094a9838073a34198a087a0a490a940a983a07380734351a3414031a3219870974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a2714351a34187317031a321 box27686_28_gram1066_run0_eq (box27686_28_gram1066_run32_eq)

def box27686_28_gram1066 : Tree 12 := .close 41 0x90a890a4a094a9838073a34198a087a0a490a940a983a07380734351a3414031a3219870974087a3a273807354714351a3414031a32187a0a273a073807375a154a1a4714371a2714351a34187317031a321
private theorem box27686_28_gram1066_checked : box27686_28_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1064_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1066_run (by decide +kernel)

def box27686_28_gram1064 : Tree 12 := .split 34 0x87a3a27354a1a4714351a341a32121303210a2737132703254a1a471a271a341a32121303210a2737132a3212130321021303210a273a051a32121305073437132717031 1 7 (-131623982314492) box27686_28_gram1065 box27686_28_gram1066
private theorem box27686_28_gram1064_checked : box27686_28_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1060_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1064_run box27686_28_gram1064_left_eq box27686_28_gram1064_right_eq box27686_28_gram1065_checked box27686_28_gram1066_checked

def box27686_28_gram1060 : Tree 12 := .split 5 0x435175a154a1a471a941 3 7 (41315422780824) box27686_28_gram1061 box27686_28_gram1064
private theorem box27686_28_gram1060_checked : box27686_28_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1054_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1060_run box27686_28_gram1060_left_eq box27686_28_gram1060_right_eq box27686_28_gram1061_checked box27686_28_gram1064_checked

def box27686_28_gram1054 : Tree 12 := .split 1 0x9741 1 10 (96415740332583) box27686_28_gram1055 box27686_28_gram1060
private theorem box27686_28_gram1054_checked : box27686_28_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1052_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1054_run box27686_28_gram1054_left_eq box27686_28_gram1054_right_eq box27686_28_gram1055_checked box27686_28_gram1060_checked

def box27686_28_gram1052 : Tree 12 := .split 1 0x9173 1 7 (-147236402463540) box27686_28_gram1053 box27686_28_gram1054
private theorem box27686_28_gram1052_checked : box27686_28_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1051_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1052_run box27686_28_gram1052_left_eq box27686_28_gram1052_right_eq box27686_28_gram1053_checked box27686_28_gram1054_checked

private def box27686_28_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1051_right.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_28_gram1067_run0 : Option (Grid 12) := box27686_28_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1067_run0_eq : (box27686_28_gram1051_right.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_28_gram1067_run0 := by decide +kernel

private theorem box27686_28_gram1067_run : box27686_28_gram1051_right.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_28_gram1067_run0 :=
  box27686_28_gram1067_run0_eq

def box27686_28_gram1067 : Tree 12 := .close 3 0x321021733271
private theorem box27686_28_gram1067_checked : box27686_28_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1067_run (by decide +kernel)

def box27686_28_gram1051 : Tree 12 := .split 0 0x0 3 7 (61675185000036) box27686_28_gram1052 box27686_28_gram1067
private theorem box27686_28_gram1051_checked : box27686_28_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1033_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1051_run box27686_28_gram1051_left_eq box27686_28_gram1051_right_eq box27686_28_gram1052_checked box27686_28_gram1067_checked

def box27686_28_gram1033 : Tree 12 := .split 9 0x32109230213032102130321021a791743271 1 10 (73869947641292) box27686_28_gram1034 box27686_28_gram1051
theorem box27686_28_gram1033_checked : box27686_28_gram1033.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1032_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1033_run box27686_28_gram1033_left_eq box27686_28_gram1033_right_eq box27686_28_gram1034_checked box27686_28_gram1051_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
