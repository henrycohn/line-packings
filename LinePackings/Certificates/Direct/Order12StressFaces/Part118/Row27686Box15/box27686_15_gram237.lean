module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram237_run : box27686_15_gram236_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram236_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram236_left

private def box27686_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram236_left 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram237_left : Option (Grid 12) := box27686_15_gram237_leftRows.map Grid.ofRows
private theorem box27686_15_gram237_left_eq : splitChild? row27686Orientation.signs box27686_15_gram236_left 0 0 1 10 (67952274218334) false = box27686_15_gram237_left := by decide +kernel

private def box27686_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram236_left 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram237_right : Option (Grid 12) := box27686_15_gram237_rightRows.map Grid.ofRows
private theorem box27686_15_gram237_right_eq : splitChild? row27686Orientation.signs box27686_15_gram236_left 0 0 1 10 (67952274218334) true = box27686_15_gram237_right := by decide +kernel

private theorem box27686_15_gram238_run : box27686_15_gram237_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram237_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram237_left

private def box27686_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram237_left 0 0 3 7 (-8386604537509) false).map Grid.toRows)
private def box27686_15_gram238_left : Option (Grid 12) := box27686_15_gram238_leftRows.map Grid.ofRows
private theorem box27686_15_gram238_left_eq : splitChild? row27686Orientation.signs box27686_15_gram237_left 0 0 3 7 (-8386604537509) false = box27686_15_gram238_left := by decide +kernel

private def box27686_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram237_left 0 0 3 7 (-8386604537509) true).map Grid.toRows)
private def box27686_15_gram238_right : Option (Grid 12) := box27686_15_gram238_rightRows.map Grid.ofRows
private theorem box27686_15_gram238_right_eq : splitChild? row27686Orientation.signs box27686_15_gram237_left 0 0 3 7 (-8386604537509) true = box27686_15_gram238_right := by decide +kernel

private def box27686_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram238_left.bind (run row27686Orientation.signs 7 0x2130327070323270703232707031))).map Grid.toRows)
private def box27686_15_gram239_run0 : Option (Grid 12) := box27686_15_gram239_run0Rows.map Grid.ofRows
private theorem box27686_15_gram239_run0_eq : (box27686_15_gram238_left.bind (run row27686Orientation.signs 7 0x2130327070323270703232707031)) = box27686_15_gram239_run0 := by decide +kernel

private theorem box27686_15_gram239_run : box27686_15_gram238_left.bind (run row27686Orientation.signs 7 0x2130327070323270703232707031) = box27686_15_gram239_run0 :=
  box27686_15_gram239_run0_eq

private def box27686_15_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram239_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram239_left : Option (Grid 12) := box27686_15_gram239_leftRows.map Grid.ofRows
private theorem box27686_15_gram239_left_eq : splitChild? row27686Orientation.signs box27686_15_gram239_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram239_left := by decide +kernel

private def box27686_15_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram239_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram239_right : Option (Grid 12) := box27686_15_gram239_rightRows.map Grid.ofRows
private theorem box27686_15_gram239_right_eq : splitChild? row27686Orientation.signs box27686_15_gram239_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram239_right := by decide +kernel

private def box27686_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram239_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_15_gram240_run0 : Option (Grid 12) := box27686_15_gram240_run0Rows.map Grid.ofRows
private theorem box27686_15_gram240_run0_eq : (box27686_15_gram239_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_15_gram240_run0 := by decide +kernel

private theorem box27686_15_gram240_run : box27686_15_gram239_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_15_gram240_run0 :=
  box27686_15_gram240_run0_eq

private def box27686_15_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram240_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram240_left : Option (Grid 12) := box27686_15_gram240_leftRows.map Grid.ofRows
private theorem box27686_15_gram240_left_eq : splitChild? row27686Orientation.signs box27686_15_gram240_run0 0 0 1 10 (44820424855727) false = box27686_15_gram240_left := by decide +kernel

private def box27686_15_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram240_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram240_right : Option (Grid 12) := box27686_15_gram240_rightRows.map Grid.ofRows
private theorem box27686_15_gram240_right_eq : splitChild? row27686Orientation.signs box27686_15_gram240_run0 0 0 1 10 (44820424855727) true = box27686_15_gram240_right := by decide +kernel

private def box27686_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram240_left.bind (run row27686Orientation.signs 14 0x874184909810917487a18471978084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_15_gram241_run0 : Option (Grid 12) := box27686_15_gram241_run0Rows.map Grid.ofRows
private theorem box27686_15_gram241_run0_eq : (box27686_15_gram240_left.bind (run row27686Orientation.signs 14 0x874184909810917487a18471978084a78173807387a187a3a471a371)) = box27686_15_gram241_run0 := by decide +kernel

private theorem box27686_15_gram241_run : box27686_15_gram240_left.bind (run row27686Orientation.signs 14 0x874184909810917487a18471978084a78173807387a187a3a471a371) = box27686_15_gram241_run0 :=
  box27686_15_gram241_run0_eq

def box27686_15_gram241 : Tree 12 := .close 14 0x874184909810917487a18471978084a78173807387a187a3a471a371
private theorem box27686_15_gram241_checked : box27686_15_gram241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram240_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram241_run (by decide +kernel)

private def box27686_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram240_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram242_run0 : Option (Grid 12) := box27686_15_gram242_run0Rows.map Grid.ofRows
private theorem box27686_15_gram242_run0_eq : (box27686_15_gram240_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_15_gram242_run0 := by decide +kernel

private theorem box27686_15_gram242_run : box27686_15_gram240_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_15_gram242_run0 :=
  box27686_15_gram242_run0_eq

def box27686_15_gram242 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_15_gram242_checked : box27686_15_gram242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram240_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram242_run (by decide +kernel)

def box27686_15_gram240 : Tree 12 := .split 1 0x7031 1 10 (44820424855727) box27686_15_gram241 box27686_15_gram242
private theorem box27686_15_gram240_checked : box27686_15_gram240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram239_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram240_run box27686_15_gram240_left_eq box27686_15_gram240_right_eq box27686_15_gram241_checked box27686_15_gram242_checked

private def box27686_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram239_right.bind (run row27686Orientation.signs 26 0xa87187417184817484934371984098308073703287a143818471321084a78173217387a132702130321087a32173a471a3717031))).map Grid.toRows)
private def box27686_15_gram243_run0 : Option (Grid 12) := box27686_15_gram243_run0Rows.map Grid.ofRows
private theorem box27686_15_gram243_run0_eq : (box27686_15_gram239_right.bind (run row27686Orientation.signs 26 0xa87187417184817484934371984098308073703287a143818471321084a78173217387a132702130321087a32173a471a3717031)) = box27686_15_gram243_run0 := by decide +kernel

private theorem box27686_15_gram243_run : box27686_15_gram239_right.bind (run row27686Orientation.signs 26 0xa87187417184817484934371984098308073703287a143818471321084a78173217387a132702130321087a32173a471a3717031) = box27686_15_gram243_run0 :=
  box27686_15_gram243_run0_eq

def box27686_15_gram243 : Tree 12 := .close 26 0xa87187417184817484934371984098308073703287a143818471321084a78173217387a132702130321087a32173a471a3717031
private theorem box27686_15_gram243_checked : box27686_15_gram243.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram239_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram243_run (by decide +kernel)

def box27686_15_gram239 : Tree 12 := .split 7 0x2130327070323270703232707031 1 7 (-91084123580941) box27686_15_gram240 box27686_15_gram243
private theorem box27686_15_gram239_checked : box27686_15_gram239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram238_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram239_run box27686_15_gram239_left_eq box27686_15_gram239_right_eq box27686_15_gram240_checked box27686_15_gram243_checked

private theorem box27686_15_gram244_run : box27686_15_gram238_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram238_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram238_right

private def box27686_15_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram238_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram244_left : Option (Grid 12) := box27686_15_gram244_leftRows.map Grid.ofRows
private theorem box27686_15_gram244_left_eq : splitChild? row27686Orientation.signs box27686_15_gram238_right 0 0 1 7 (-91084123580941) false = box27686_15_gram244_left := by decide +kernel

private def box27686_15_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram238_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram244_right : Option (Grid 12) := box27686_15_gram244_rightRows.map Grid.ofRows
private theorem box27686_15_gram244_right_eq : splitChild? row27686Orientation.signs box27686_15_gram238_right 0 0 1 7 (-91084123580941) true = box27686_15_gram244_right := by decide +kernel

private def box27686_15_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram244_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_15_gram245_run0 : Option (Grid 12) := box27686_15_gram245_run0Rows.map Grid.ofRows
private theorem box27686_15_gram245_run0_eq : (box27686_15_gram244_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_15_gram245_run0 := by decide +kernel

private theorem box27686_15_gram245_run : box27686_15_gram244_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_15_gram245_run0 :=
  box27686_15_gram245_run0_eq

private def box27686_15_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram245_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram245_left : Option (Grid 12) := box27686_15_gram245_leftRows.map Grid.ofRows
private theorem box27686_15_gram245_left_eq : splitChild? row27686Orientation.signs box27686_15_gram245_run0 0 0 1 10 (44820424855727) false = box27686_15_gram245_left := by decide +kernel

private def box27686_15_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram245_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram245_right : Option (Grid 12) := box27686_15_gram245_rightRows.map Grid.ofRows
private theorem box27686_15_gram245_right_eq : splitChild? row27686Orientation.signs box27686_15_gram245_run0 0 0 1 10 (44820424855727) true = box27686_15_gram245_right := by decide +kernel

private def box27686_15_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram245_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_15_gram246_run0 : Option (Grid 12) := box27686_15_gram246_run0Rows.map Grid.ofRows
private theorem box27686_15_gram246_run0_eq : (box27686_15_gram245_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram246_run0 := by decide +kernel

private theorem box27686_15_gram246_run : box27686_15_gram245_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram246_run0 :=
  box27686_15_gram246_run0_eq

private def box27686_15_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram246_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram246_left : Option (Grid 12) := box27686_15_gram246_leftRows.map Grid.ofRows
private theorem box27686_15_gram246_left_eq : splitChild? row27686Orientation.signs box27686_15_gram246_run0 0 0 3 7 (3565060736462) false = box27686_15_gram246_left := by decide +kernel

private def box27686_15_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram246_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram246_right : Option (Grid 12) := box27686_15_gram246_rightRows.map Grid.ofRows
private theorem box27686_15_gram246_right_eq : splitChild? row27686Orientation.signs box27686_15_gram246_run0 0 0 3 7 (3565060736462) true = box27686_15_gram246_right := by decide +kernel

private def box27686_15_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram246_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram247_run0 : Option (Grid 12) := box27686_15_gram247_run0Rows.map Grid.ofRows
private theorem box27686_15_gram247_run0_eq : (box27686_15_gram246_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_15_gram247_run0 := by decide +kernel

private theorem box27686_15_gram247_run : box27686_15_gram246_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_15_gram247_run0 :=
  box27686_15_gram247_run0_eq

def box27686_15_gram247 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_15_gram247_checked : box27686_15_gram247.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram246_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram247_run (by decide +kernel)

private def box27686_15_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram246_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_15_gram248_run0 : Option (Grid 12) := box27686_15_gram248_run0Rows.map Grid.ofRows
private theorem box27686_15_gram248_run0_eq : (box27686_15_gram246_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_15_gram248_run0 := by decide +kernel

private theorem box27686_15_gram248_run : box27686_15_gram246_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_15_gram248_run0 :=
  box27686_15_gram248_run0_eq

def box27686_15_gram248 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_15_gram248_checked : box27686_15_gram248.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram246_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram248_run (by decide +kernel)

def box27686_15_gram246 : Tree 12 := .split 1 0xa471 3 7 (3565060736462) box27686_15_gram247 box27686_15_gram248
private theorem box27686_15_gram246_checked : box27686_15_gram246.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram245_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram246_run box27686_15_gram246_left_eq box27686_15_gram246_right_eq box27686_15_gram247_checked box27686_15_gram248_checked

private def box27686_15_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram245_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram249_run0 : Option (Grid 12) := box27686_15_gram249_run0Rows.map Grid.ofRows
private theorem box27686_15_gram249_run0_eq : (box27686_15_gram245_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_15_gram249_run0 := by decide +kernel

private theorem box27686_15_gram249_run : box27686_15_gram245_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371) = box27686_15_gram249_run0 :=
  box27686_15_gram249_run0_eq

def box27686_15_gram249 : Tree 12 := .close 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_15_gram249_checked : box27686_15_gram249.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram245_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram249_run (by decide +kernel)

def box27686_15_gram245 : Tree 12 := .split 2 0x84717031 1 10 (44820424855727) box27686_15_gram246 box27686_15_gram249
private theorem box27686_15_gram245_checked : box27686_15_gram245.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram244_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram245_run box27686_15_gram245_left_eq box27686_15_gram245_right_eq box27686_15_gram246_checked box27686_15_gram249_checked

private def box27686_15_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram244_right.bind (run row27686Orientation.signs 26 0x91749783917387a197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_15_gram250_run0 : Option (Grid 12) := box27686_15_gram250_run0Rows.map Grid.ofRows
private theorem box27686_15_gram250_run0_eq : (box27686_15_gram244_right.bind (run row27686Orientation.signs 26 0x91749783917387a197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031)) = box27686_15_gram250_run0 := by decide +kernel

private theorem box27686_15_gram250_run : box27686_15_gram244_right.bind (run row27686Orientation.signs 26 0x91749783917387a197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031) = box27686_15_gram250_run0 :=
  box27686_15_gram250_run0_eq

def box27686_15_gram250 : Tree 12 := .close 26 0x91749783917387a197819731819091809810809491749783807387a184719840983084a78173807387a187a3a4718471a3717031
private theorem box27686_15_gram250_checked : box27686_15_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram244_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram250_run (by decide +kernel)

def box27686_15_gram244 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram245 box27686_15_gram250
private theorem box27686_15_gram244_checked : box27686_15_gram244.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram238_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram244_run box27686_15_gram244_left_eq box27686_15_gram244_right_eq box27686_15_gram245_checked box27686_15_gram250_checked

def box27686_15_gram238 : Tree 12 := .split 0 0x0 3 7 (-8386604537509) box27686_15_gram239 box27686_15_gram244
private theorem box27686_15_gram238_checked : box27686_15_gram238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram237_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram238_run box27686_15_gram238_left_eq box27686_15_gram238_right_eq box27686_15_gram239_checked box27686_15_gram244_checked

private def box27686_15_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram237_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_15_gram251_run0 : Option (Grid 12) := box27686_15_gram251_run0Rows.map Grid.ofRows
private theorem box27686_15_gram251_run0_eq : (box27686_15_gram237_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_15_gram251_run0 := by decide +kernel

private theorem box27686_15_gram251_run : box27686_15_gram237_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_15_gram251_run0 :=
  box27686_15_gram251_run0_eq

private def box27686_15_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram251_run0 0 0 3 7 (-8386604537509) false).map Grid.toRows)
private def box27686_15_gram251_left : Option (Grid 12) := box27686_15_gram251_leftRows.map Grid.ofRows
private theorem box27686_15_gram251_left_eq : splitChild? row27686Orientation.signs box27686_15_gram251_run0 0 0 3 7 (-8386604537509) false = box27686_15_gram251_left := by decide +kernel

private def box27686_15_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram251_run0 0 0 3 7 (-8386604537509) true).map Grid.toRows)
private def box27686_15_gram251_right : Option (Grid 12) := box27686_15_gram251_rightRows.map Grid.ofRows
private theorem box27686_15_gram251_right_eq : splitChild? row27686Orientation.signs box27686_15_gram251_run0 0 0 3 7 (-8386604537509) true = box27686_15_gram251_right := by decide +kernel

private theorem box27686_15_gram252_run : box27686_15_gram251_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram251_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram251_left

private def box27686_15_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram251_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram252_left : Option (Grid 12) := box27686_15_gram252_leftRows.map Grid.ofRows
private theorem box27686_15_gram252_left_eq : splitChild? row27686Orientation.signs box27686_15_gram251_left 0 0 1 7 (-91084123580941) false = box27686_15_gram252_left := by decide +kernel

private def box27686_15_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram251_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram252_right : Option (Grid 12) := box27686_15_gram252_rightRows.map Grid.ofRows
private theorem box27686_15_gram252_right_eq : splitChild? row27686Orientation.signs box27686_15_gram251_left 0 0 1 7 (-91084123580941) true = box27686_15_gram252_right := by decide +kernel

private def box27686_15_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram252_left.bind (run row27686Orientation.signs 6 0x91434371437575a154717031))).map Grid.toRows)
private def box27686_15_gram253_run0 : Option (Grid 12) := box27686_15_gram253_run0Rows.map Grid.ofRows
private theorem box27686_15_gram253_run0_eq : (box27686_15_gram252_left.bind (run row27686Orientation.signs 6 0x91434371437575a154717031)) = box27686_15_gram253_run0 := by decide +kernel

private theorem box27686_15_gram253_run : box27686_15_gram252_left.bind (run row27686Orientation.signs 6 0x91434371437575a154717031) = box27686_15_gram253_run0 :=
  box27686_15_gram253_run0_eq

private def box27686_15_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram253_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram253_left : Option (Grid 12) := box27686_15_gram253_leftRows.map Grid.ofRows
private theorem box27686_15_gram253_left_eq : splitChild? row27686Orientation.signs box27686_15_gram253_run0 0 0 1 10 (91084123580941) false = box27686_15_gram253_left := by decide +kernel

private def box27686_15_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram253_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram253_right : Option (Grid 12) := box27686_15_gram253_rightRows.map Grid.ofRows
private theorem box27686_15_gram253_right_eq : splitChild? row27686Orientation.signs box27686_15_gram253_run0 0 0 1 10 (91084123580941) true = box27686_15_gram253_right := by decide +kernel

private def box27686_15_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram253_left.bind (run row27686Orientation.signs 7 0x817484939810807387a187a3a371))).map Grid.toRows)
private def box27686_15_gram254_run0 : Option (Grid 12) := box27686_15_gram254_run0Rows.map Grid.ofRows
private theorem box27686_15_gram254_run0_eq : (box27686_15_gram253_left.bind (run row27686Orientation.signs 7 0x817484939810807387a187a3a371)) = box27686_15_gram254_run0 := by decide +kernel

private theorem box27686_15_gram254_run : box27686_15_gram253_left.bind (run row27686Orientation.signs 7 0x817484939810807387a187a3a371) = box27686_15_gram254_run0 :=
  box27686_15_gram254_run0_eq

def box27686_15_gram254 : Tree 12 := .close 7 0x817484939810807387a187a3a371
private theorem box27686_15_gram254_checked : box27686_15_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram253_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram254_run (by decide +kernel)

private def box27686_15_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram253_right.bind (run row27686Orientation.signs 19 0x71a881a77184817487a18741817387418493984084938471981084a7807387a187a3a341a471))).map Grid.toRows)
private def box27686_15_gram255_run0 : Option (Grid 12) := box27686_15_gram255_run0Rows.map Grid.ofRows
private theorem box27686_15_gram255_run0_eq : (box27686_15_gram253_right.bind (run row27686Orientation.signs 19 0x71a881a77184817487a18741817387418493984084938471981084a7807387a187a3a341a471)) = box27686_15_gram255_run0 := by decide +kernel

private theorem box27686_15_gram255_run : box27686_15_gram253_right.bind (run row27686Orientation.signs 19 0x71a881a77184817487a18741817387418493984084938471981084a7807387a187a3a341a471) = box27686_15_gram255_run0 :=
  box27686_15_gram255_run0_eq

def box27686_15_gram255 : Tree 12 := .close 19 0x71a881a77184817487a18741817387418493984084938471981084a7807387a187a3a341a471
private theorem box27686_15_gram255_checked : box27686_15_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram253_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram255_run (by decide +kernel)

def box27686_15_gram253 : Tree 12 := .split 6 0x91434371437575a154717031 1 10 (91084123580941) box27686_15_gram254 box27686_15_gram255
private theorem box27686_15_gram253_checked : box27686_15_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram252_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram253_run box27686_15_gram253_left_eq box27686_15_gram253_right_eq box27686_15_gram254_checked box27686_15_gram255_checked

private def box27686_15_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram252_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_15_gram256_run0 : Option (Grid 12) := box27686_15_gram256_run0Rows.map Grid.ofRows
private theorem box27686_15_gram256_run0_eq : (box27686_15_gram252_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_15_gram256_run0 := by decide +kernel

private theorem box27686_15_gram256_run : box27686_15_gram252_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_15_gram256_run0 :=
  box27686_15_gram256_run0_eq

private def box27686_15_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram256_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram256_left : Option (Grid 12) := box27686_15_gram256_leftRows.map Grid.ofRows
private theorem box27686_15_gram256_left_eq : splitChild? row27686Orientation.signs box27686_15_gram256_run0 0 0 1 10 (91084123580941) false = box27686_15_gram256_left := by decide +kernel

private def box27686_15_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram256_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram256_right : Option (Grid 12) := box27686_15_gram256_rightRows.map Grid.ofRows
private theorem box27686_15_gram256_right_eq : splitChild? row27686Orientation.signs box27686_15_gram256_run0 0 0 1 10 (91084123580941) true = box27686_15_gram256_right := by decide +kernel

private def box27686_15_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram256_left.bind (run row27686Orientation.signs 24 0x8174849387a143919810917481748493978387a197419810817380739143703287a143714375817387a175a154a1a471))).map Grid.toRows)
private def box27686_15_gram257_run0 : Option (Grid 12) := box27686_15_gram257_run0Rows.map Grid.ofRows
private theorem box27686_15_gram257_run0_eq : (box27686_15_gram256_left.bind (run row27686Orientation.signs 24 0x8174849387a143919810917481748493978387a197419810817380739143703287a143714375817387a175a154a1a471)) = box27686_15_gram257_run0 := by decide +kernel

private theorem box27686_15_gram257_run : box27686_15_gram256_left.bind (run row27686Orientation.signs 24 0x8174849387a143919810917481748493978387a197419810817380739143703287a143714375817387a175a154a1a471) = box27686_15_gram257_run0 :=
  box27686_15_gram257_run0_eq

def box27686_15_gram257 : Tree 12 := .close 24 0x8174849387a143919810917481748493978387a197419810817380739143703287a143714375817387a175a154a1a471
private theorem box27686_15_gram257_checked : box27686_15_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram256_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram257_run (by decide +kernel)

private def box27686_15_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram256_right.bind (run row27686Orientation.signs 9 0x9741914343715041437587a175a154a1a471))).map Grid.toRows)
private def box27686_15_gram258_run0 : Option (Grid 12) := box27686_15_gram258_run0Rows.map Grid.ofRows
private theorem box27686_15_gram258_run0_eq : (box27686_15_gram256_right.bind (run row27686Orientation.signs 9 0x9741914343715041437587a175a154a1a471)) = box27686_15_gram258_run0 := by decide +kernel

private theorem box27686_15_gram258_run : box27686_15_gram256_right.bind (run row27686Orientation.signs 9 0x9741914343715041437587a175a154a1a471) = box27686_15_gram258_run0 :=
  box27686_15_gram258_run0_eq

private def box27686_15_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram258_run0 0 0 3 7 (-20338269811481) false).map Grid.toRows)
private def box27686_15_gram258_left : Option (Grid 12) := box27686_15_gram258_leftRows.map Grid.ofRows
private theorem box27686_15_gram258_left_eq : splitChild? row27686Orientation.signs box27686_15_gram258_run0 0 0 3 7 (-20338269811481) false = box27686_15_gram258_left := by decide +kernel

private def box27686_15_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram258_run0 0 0 3 7 (-20338269811481) true).map Grid.toRows)
private def box27686_15_gram258_right : Option (Grid 12) := box27686_15_gram258_rightRows.map Grid.ofRows
private theorem box27686_15_gram258_right_eq : splitChild? row27686Orientation.signs box27686_15_gram258_run0 0 0 3 7 (-20338269811481) true = box27686_15_gram258_right := by decide +kernel

private def box27686_15_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram258_left.bind (run row27686Orientation.signs 32 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a184718741213032108173217387a1847187412130321084938173217387a1984021303210849381732173807387a18471537140312130321075a384738173217370329871a371437197312130))).map Grid.toRows)
private def box27686_15_gram259_run0 : Option (Grid 12) := box27686_15_gram259_run0Rows.map Grid.ofRows
private theorem box27686_15_gram259_run0_eq : (box27686_15_gram258_left.bind (run row27686Orientation.signs 32 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a184718741213032108173217387a1847187412130321084938173217387a1984021303210849381732173807387a18471537140312130321075a384738173217370329871a371437197312130)) = box27686_15_gram259_run0 := by decide +kernel

private def box27686_15_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram259_run0.bind (run row27686Orientation.signs 32 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a1847187412130321081732173))).map Grid.toRows)
private def box27686_15_gram259_run32 : Option (Grid 12) := box27686_15_gram259_run32Rows.map Grid.ofRows
private theorem box27686_15_gram259_run32_eq : (box27686_15_gram259_run0.bind (run row27686Orientation.signs 32 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a1847187412130321081732173)) = box27686_15_gram259_run32 := by decide +kernel

private def box27686_15_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram259_run32.bind (run row27686Orientation.signs 28 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140))).map Grid.toRows)
private def box27686_15_gram259_run64 : Option (Grid 12) := box27686_15_gram259_run64Rows.map Grid.ofRows
private theorem box27686_15_gram259_run64_eq : (box27686_15_gram259_run32.bind (run row27686Orientation.signs 28 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140)) = box27686_15_gram259_run64 := by decide +kernel

private theorem box27686_15_gram259_run : box27686_15_gram258_left.bind (run row27686Orientation.signs 92 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a184718741213032108173217387a1847187412130321084938173217387a1984021303210849381732173807387a18471537140312130321075a384738173217370329871a371437197312130) = box27686_15_gram259_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a184718741213032108173217387a1847187412130321084938173217387a1984021303210849381732173807387a18471537140312130321075a384738173217370329871a371437197312130 box27686_15_gram259_run0_eq (run_from_eq row27686Orientation.signs 32 28 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a1847187412130321081732173 box27686_15_gram259_run32_eq (box27686_15_gram259_run64_eq))

def box27686_15_gram259 : Tree 12 := .close 92 0x10535362321063b996b8b39898735073967287a1862197407094978392839083987382738173217380736152703287a18091974187419140321091749783908352738173217387a1874180419840213063203210817321738073703287a184718741213032108173217387a184718741213032108173217387a1847187412130321084938173217387a1984021303210849381732173807387a18471537140312130321075a384738173217370329871a371437197312130
private theorem box27686_15_gram259_checked : box27686_15_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram259_run (by decide +kernel)

private def box27686_15_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram258_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b398917497839873817387a1874197318173217387a18741917484939783817387a18471984021303210849381732173807387a1847153712130981075a3847381738073a371))).map Grid.toRows)
private def box27686_15_gram260_run0 : Option (Grid 12) := box27686_15_gram260_run0Rows.map Grid.ofRows
private theorem box27686_15_gram260_run0_eq : (box27686_15_gram258_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b398917497839873817387a1874197318173217387a18741917484939783817387a18471984021303210849381732173807387a1847153712130981075a3847381738073a371)) = box27686_15_gram260_run0 := by decide +kernel

private def box27686_15_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram260_run0.bind (run row27686Orientation.signs 23 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b39891749783))).map Grid.toRows)
private def box27686_15_gram260_run32 : Option (Grid 12) := box27686_15_gram260_run32Rows.map Grid.ofRows
private theorem box27686_15_gram260_run32_eq : (box27686_15_gram260_run0.bind (run row27686Orientation.signs 23 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b39891749783)) = box27686_15_gram260_run32 := by decide +kernel

private theorem box27686_15_gram260_run : box27686_15_gram258_right.bind (run row27686Orientation.signs 55 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b398917497839873817387a1874197318173217387a18741917484939783817387a18471984021303210849381732173807387a1847153712130981075a3847381738073a371) = box27686_15_gram260_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b398917497839873817387a1874197318173217387a18741917484939783817387a18471984021303210849381732173807387a1847153712130981075a3847381738073a371 box27686_15_gram260_run0_eq (box27686_15_gram260_run32_eq)

def box27686_15_gram260 : Tree 12 := .close 55 0x52b6b573b2735273b753b78187413210b398b198b7949174b19397839873217387a1973121303210b398917497839873817387a1874197318173217387a18741917484939783817387a18471984021303210849381732173807387a1847153712130981075a3847381738073a371
private theorem box27686_15_gram260_checked : box27686_15_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram258_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram260_run (by decide +kernel)

def box27686_15_gram258 : Tree 12 := .split 9 0x9741914343715041437587a175a154a1a471 3 7 (-20338269811481) box27686_15_gram259 box27686_15_gram260
private theorem box27686_15_gram258_checked : box27686_15_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram256_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram258_run box27686_15_gram258_left_eq box27686_15_gram258_right_eq box27686_15_gram259_checked box27686_15_gram260_checked

def box27686_15_gram256 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (91084123580941) box27686_15_gram257 box27686_15_gram258
private theorem box27686_15_gram256_checked : box27686_15_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram252_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram256_run box27686_15_gram256_left_eq box27686_15_gram256_right_eq box27686_15_gram257_checked box27686_15_gram258_checked

def box27686_15_gram252 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram253 box27686_15_gram256
private theorem box27686_15_gram252_checked : box27686_15_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram251_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram252_run box27686_15_gram252_left_eq box27686_15_gram252_right_eq box27686_15_gram253_checked box27686_15_gram256_checked

private theorem box27686_15_gram261_run : box27686_15_gram251_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram251_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram251_right

private def box27686_15_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram251_right 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram261_left : Option (Grid 12) := box27686_15_gram261_leftRows.map Grid.ofRows
private theorem box27686_15_gram261_left_eq : splitChild? row27686Orientation.signs box27686_15_gram251_right 0 0 1 7 (-91084123580941) false = box27686_15_gram261_left := by decide +kernel

private def box27686_15_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram251_right 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram261_right : Option (Grid 12) := box27686_15_gram261_rightRows.map Grid.ofRows
private theorem box27686_15_gram261_right_eq : splitChild? row27686Orientation.signs box27686_15_gram251_right 0 0 1 7 (-91084123580941) true = box27686_15_gram261_right := by decide +kernel

private def box27686_15_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram261_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_15_gram262_run0 : Option (Grid 12) := box27686_15_gram262_run0Rows.map Grid.ofRows
private theorem box27686_15_gram262_run0_eq : (box27686_15_gram261_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_15_gram262_run0 := by decide +kernel

private theorem box27686_15_gram262_run : box27686_15_gram261_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_15_gram262_run0 :=
  box27686_15_gram262_run0_eq

private def box27686_15_gram262_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram262_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram262_left : Option (Grid 12) := box27686_15_gram262_leftRows.map Grid.ofRows
private theorem box27686_15_gram262_left_eq : splitChild? row27686Orientation.signs box27686_15_gram262_run0 0 0 1 10 (91084123580941) false = box27686_15_gram262_left := by decide +kernel

private def box27686_15_gram262_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram262_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram262_right : Option (Grid 12) := box27686_15_gram262_rightRows.map Grid.ofRows
private theorem box27686_15_gram262_right_eq : splitChild? row27686Orientation.signs box27686_15_gram262_run0 0 0 1 10 (91084123580941) true = box27686_15_gram262_right := by decide +kernel

private def box27686_15_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram262_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram263_run0 : Option (Grid 12) := box27686_15_gram263_run0Rows.map Grid.ofRows
private theorem box27686_15_gram263_run0_eq : (box27686_15_gram262_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371)) = box27686_15_gram263_run0 := by decide +kernel

private theorem box27686_15_gram263_run : box27686_15_gram262_left.bind (run row27686Orientation.signs 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371) = box27686_15_gram263_run0 :=
  box27686_15_gram263_run0_eq

def box27686_15_gram263 : Tree 12 := .close 17 0x8174849387a198719741918081738073914387a14371437587a375a154a1a471a371
private theorem box27686_15_gram263_checked : box27686_15_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram262_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram263_run (by decide +kernel)

private def box27686_15_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram262_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471))).map Grid.toRows)
private def box27686_15_gram264_run0 : Option (Grid 12) := box27686_15_gram264_run0Rows.map Grid.ofRows
private theorem box27686_15_gram264_run0_eq : (box27686_15_gram262_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471)) = box27686_15_gram264_run0 := by decide +kernel

private theorem box27686_15_gram264_run : box27686_15_gram262_right.bind (run row27686Orientation.signs 6 0x91434371437575a154a1a471) = box27686_15_gram264_run0 :=
  box27686_15_gram264_run0_eq

private def box27686_15_gram264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram264_run0 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram264_left : Option (Grid 12) := box27686_15_gram264_leftRows.map Grid.ofRows
private theorem box27686_15_gram264_left_eq : splitChild? row27686Orientation.signs box27686_15_gram264_run0 0 0 3 7 (3565060736462) false = box27686_15_gram264_left := by decide +kernel

private def box27686_15_gram264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram264_run0 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram264_right : Option (Grid 12) := box27686_15_gram264_rightRows.map Grid.ofRows
private theorem box27686_15_gram264_right_eq : splitChild? row27686Orientation.signs box27686_15_gram264_run0 0 0 3 7 (3565060736462) true = box27686_15_gram264_right := by decide +kernel

private def box27686_15_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram264_left.bind (run row27686Orientation.signs 17 0x987387a19731819091749783807387a198108173807387a187a39143a37143717031))).map Grid.toRows)
private def box27686_15_gram265_run0 : Option (Grid 12) := box27686_15_gram265_run0Rows.map Grid.ofRows
private theorem box27686_15_gram265_run0_eq : (box27686_15_gram264_left.bind (run row27686Orientation.signs 17 0x987387a19731819091749783807387a198108173807387a187a39143a37143717031)) = box27686_15_gram265_run0 := by decide +kernel

private theorem box27686_15_gram265_run : box27686_15_gram264_left.bind (run row27686Orientation.signs 17 0x987387a19731819091749783807387a198108173807387a187a39143a37143717031) = box27686_15_gram265_run0 :=
  box27686_15_gram265_run0_eq

def box27686_15_gram265 : Tree 12 := .close 17 0x987387a19731819091749783807387a198108173807387a187a39143a37143717031
private theorem box27686_15_gram265_checked : box27686_15_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram264_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram265_run (by decide +kernel)

private def box27686_15_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram264_right.bind (run row27686Orientation.signs 14 0xa981a9719731819091809810917497839810807387a187a3a3717031))).map Grid.toRows)
private def box27686_15_gram266_run0 : Option (Grid 12) := box27686_15_gram266_run0Rows.map Grid.ofRows
private theorem box27686_15_gram266_run0_eq : (box27686_15_gram264_right.bind (run row27686Orientation.signs 14 0xa981a9719731819091809810917497839810807387a187a3a3717031)) = box27686_15_gram266_run0 := by decide +kernel

private theorem box27686_15_gram266_run : box27686_15_gram264_right.bind (run row27686Orientation.signs 14 0xa981a9719731819091809810917497839810807387a187a3a3717031) = box27686_15_gram266_run0 :=
  box27686_15_gram266_run0_eq

def box27686_15_gram266 : Tree 12 := .close 14 0xa981a9719731819091809810917497839810807387a187a3a3717031
private theorem box27686_15_gram266_checked : box27686_15_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram264_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram266_run (by decide +kernel)

def box27686_15_gram264 : Tree 12 := .split 6 0x91434371437575a154a1a471 3 7 (3565060736462) box27686_15_gram265 box27686_15_gram266
private theorem box27686_15_gram264_checked : box27686_15_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram262_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram264_run box27686_15_gram264_left_eq box27686_15_gram264_right_eq box27686_15_gram265_checked box27686_15_gram266_checked

def box27686_15_gram262 : Tree 12 := .split 1 0x7031 1 10 (91084123580941) box27686_15_gram263 box27686_15_gram264
private theorem box27686_15_gram262_checked : box27686_15_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram261_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram262_run box27686_15_gram262_left_eq box27686_15_gram262_right_eq box27686_15_gram263_checked box27686_15_gram264_checked

private def box27686_15_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram261_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_15_gram267_run0 : Option (Grid 12) := box27686_15_gram267_run0Rows.map Grid.ofRows
private theorem box27686_15_gram267_run0_eq : (box27686_15_gram261_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_15_gram267_run0 := by decide +kernel

private theorem box27686_15_gram267_run : box27686_15_gram261_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_15_gram267_run0 :=
  box27686_15_gram267_run0_eq

private def box27686_15_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram267_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram267_left : Option (Grid 12) := box27686_15_gram267_leftRows.map Grid.ofRows
private theorem box27686_15_gram267_left_eq : splitChild? row27686Orientation.signs box27686_15_gram267_run0 0 0 1 10 (91084123580941) false = box27686_15_gram267_left := by decide +kernel

private def box27686_15_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram267_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram267_right : Option (Grid 12) := box27686_15_gram267_rightRows.map Grid.ofRows
private theorem box27686_15_gram267_right_eq : splitChild? row27686Orientation.signs box27686_15_gram267_run0 0 0 1 10 (91084123580941) true = box27686_15_gram267_right := by decide +kernel

private def box27686_15_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram267_left.bind (run row27686Orientation.signs 31 0x7193978387a17391973181907184917484939783807387a184719741918098409810849381738073914387a184a1437184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_15_gram268_run0 : Option (Grid 12) := box27686_15_gram268_run0Rows.map Grid.ofRows
private theorem box27686_15_gram268_run0_eq : (box27686_15_gram267_left.bind (run row27686Orientation.signs 31 0x7193978387a17391973181907184917484939783807387a184719741918098409810849381738073914387a184a1437184a74375817387a175a154a1a471)) = box27686_15_gram268_run0 := by decide +kernel

private theorem box27686_15_gram268_run : box27686_15_gram267_left.bind (run row27686Orientation.signs 31 0x7193978387a17391973181907184917484939783807387a184719741918098409810849381738073914387a184a1437184a74375817387a175a154a1a471) = box27686_15_gram268_run0 :=
  box27686_15_gram268_run0_eq

def box27686_15_gram268 : Tree 12 := .close 31 0x7193978387a17391973181907184917484939783807387a184719741918098409810849381738073914387a184a1437184a74375817387a175a154a1a471
private theorem box27686_15_gram268_checked : box27686_15_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram268_run (by decide +kernel)

private def box27686_15_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram267_right.bind (run row27686Orientation.signs 32 0x84938173807387a1984084938473817387a19840849384738173807387a181739853954387a19541403185738173914387a153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_15_gram269_run0 : Option (Grid 12) := box27686_15_gram269_run0Rows.map Grid.ofRows
private theorem box27686_15_gram269_run0_eq : (box27686_15_gram267_right.bind (run row27686Orientation.signs 32 0x84938173807387a1984084938473817387a19840849384738173807387a181739853954387a19541403185738173914387a153714371437587a375a154a1a471a371)) = box27686_15_gram269_run0 := by decide +kernel

private def box27686_15_gram269_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram269_run0.bind (run row27686Orientation.signs 1 0x8493))).map Grid.toRows)
private def box27686_15_gram269_run32 : Option (Grid 12) := box27686_15_gram269_run32Rows.map Grid.ofRows
private theorem box27686_15_gram269_run32_eq : (box27686_15_gram269_run0.bind (run row27686Orientation.signs 1 0x8493)) = box27686_15_gram269_run32 := by decide +kernel

private theorem box27686_15_gram269_run : box27686_15_gram267_right.bind (run row27686Orientation.signs 33 0x84938173807387a1984084938473817387a19840849384738173807387a181739853954387a19541403185738173914387a153714371437587a375a154a1a471a371) = box27686_15_gram269_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x84938173807387a1984084938473817387a19840849384738173807387a181739853954387a19541403185738173914387a153714371437587a375a154a1a471a371 box27686_15_gram269_run0_eq (box27686_15_gram269_run32_eq)

private def box27686_15_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram269_run32 0 0 3 7 (3565060736462) false).map Grid.toRows)
private def box27686_15_gram269_left : Option (Grid 12) := box27686_15_gram269_leftRows.map Grid.ofRows
private theorem box27686_15_gram269_left_eq : splitChild? row27686Orientation.signs box27686_15_gram269_run32 0 0 3 7 (3565060736462) false = box27686_15_gram269_left := by decide +kernel

private def box27686_15_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram269_run32 0 0 3 7 (3565060736462) true).map Grid.toRows)
private def box27686_15_gram269_right : Option (Grid 12) := box27686_15_gram269_rightRows.map Grid.ofRows
private theorem box27686_15_gram269_right_eq : splitChild? row27686Orientation.signs box27686_15_gram269_run32 0 0 3 7 (3565060736462) true = box27686_15_gram269_right := by decide +kernel

private def box27686_15_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram269_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210b3989174978398738173217387a187419731213032109174849397838173217387a184719810321091749783847381732173807387a153714371703132709840))).map Grid.toRows)
private def box27686_15_gram270_run0 : Option (Grid 12) := box27686_15_gram270_run0Rows.map Grid.ofRows
private theorem box27686_15_gram270_run0_eq : (box27686_15_gram269_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210b3989174978398738173217387a187419731213032109174849397838173217387a184719810321091749783847381732173807387a153714371703132709840)) = box27686_15_gram270_run0 := by decide +kernel

private def box27686_15_gram270_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram270_run0.bind (run row27686Orientation.signs 21 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210))).map Grid.toRows)
private def box27686_15_gram270_run32 : Option (Grid 12) := box27686_15_gram270_run32Rows.map Grid.ofRows
private theorem box27686_15_gram270_run32_eq : (box27686_15_gram270_run0.bind (run row27686Orientation.signs 21 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210)) = box27686_15_gram270_run32 := by decide +kernel

private theorem box27686_15_gram270_run : box27686_15_gram269_left.bind (run row27686Orientation.signs 53 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210b3989174978398738173217387a187419731213032109174849397838173217387a184719810321091749783847381732173807387a153714371703132709840) = box27686_15_gram270_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210b3989174978398738173217387a187419731213032109174849397838173217387a184719810321091749783847381732173807387a153714371703132709840 box27686_15_gram270_run0_eq (box27686_15_gram270_run32_eq)

def box27686_15_gram270 : Tree 12 := .close 53 0x52b6b573b2735273b753b78187413210b398b198b7949174b193978398738173217387a1973121303210b3989174978398738173217387a187419731213032109174849397838173217387a184719810321091749783847381732173807387a153714371703132709840
private theorem box27686_15_gram270_checked : box27686_15_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram269_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram270_run (by decide +kernel)

private def box27686_15_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram269_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781874184903270b398b198b794b183908370839873807387a180919731b3989174978398739173817387a187419731917484939783817387a18471981091749783847381738073))).map Grid.toRows)
private def box27686_15_gram271_run0 : Option (Grid 12) := box27686_15_gram271_run0Rows.map Grid.ofRows
private theorem box27686_15_gram271_run0_eq : (box27686_15_gram269_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b781874184903270b398b198b794b183908370839873807387a180919731b3989174978398739173817387a187419731917484939783817387a18471981091749783847381738073)) = box27686_15_gram271_run0 := by decide +kernel

private def box27686_15_gram271_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram271_run0.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b753b781874184903270))).map Grid.toRows)
private def box27686_15_gram271_run32 : Option (Grid 12) := box27686_15_gram271_run32Rows.map Grid.ofRows
private theorem box27686_15_gram271_run32_eq : (box27686_15_gram271_run0.bind (run row27686Orientation.signs 9 0x52b6b573b2735273b753b781874184903270)) = box27686_15_gram271_run32 := by decide +kernel

private theorem box27686_15_gram271_run : box27686_15_gram269_right.bind (run row27686Orientation.signs 41 0x52b6b573b2735273b753b781874184903270b398b198b794b183908370839873807387a180919731b3989174978398739173817387a187419731917484939783817387a18471981091749783847381738073) = box27686_15_gram271_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b573b2735273b753b781874184903270b398b198b794b183908370839873807387a180919731b3989174978398739173817387a187419731917484939783817387a18471981091749783847381738073 box27686_15_gram271_run0_eq (box27686_15_gram271_run32_eq)

def box27686_15_gram271 : Tree 12 := .close 41 0x52b6b573b2735273b753b781874184903270b398b198b794b183908370839873807387a180919731b3989174978398739173817387a187419731917484939783817387a18471981091749783847381738073
private theorem box27686_15_gram271_checked : box27686_15_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram269_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram271_run (by decide +kernel)

def box27686_15_gram269 : Tree 12 := .split 33 0x84938173807387a1984084938473817387a19840849384738173807387a181739853954387a19541403185738173914387a153714371437587a375a154a1a471a371 3 7 (3565060736462) box27686_15_gram270 box27686_15_gram271
private theorem box27686_15_gram269_checked : box27686_15_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram267_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram269_run box27686_15_gram269_left_eq box27686_15_gram269_right_eq box27686_15_gram270_checked box27686_15_gram271_checked

def box27686_15_gram267 : Tree 12 := .split 3 0x87a3a3717031 1 10 (91084123580941) box27686_15_gram268 box27686_15_gram269
private theorem box27686_15_gram267_checked : box27686_15_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram261_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram267_run box27686_15_gram267_left_eq box27686_15_gram267_right_eq box27686_15_gram268_checked box27686_15_gram269_checked

def box27686_15_gram261 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram262 box27686_15_gram267
private theorem box27686_15_gram261_checked : box27686_15_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram251_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram261_run box27686_15_gram261_left_eq box27686_15_gram261_right_eq box27686_15_gram262_checked box27686_15_gram267_checked

def box27686_15_gram251 : Tree 12 := .split 1 0x75a1 3 7 (-8386604537509) box27686_15_gram252 box27686_15_gram261
private theorem box27686_15_gram251_checked : box27686_15_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram237_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram251_run box27686_15_gram251_left_eq box27686_15_gram251_right_eq box27686_15_gram252_checked box27686_15_gram261_checked

def box27686_15_gram237 : Tree 12 := .split 0 0x0 1 10 (67952274218334) box27686_15_gram238 box27686_15_gram251
theorem box27686_15_gram237_checked : box27686_15_gram237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram236_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram237_run box27686_15_gram237_left_eq box27686_15_gram237_right_eq box27686_15_gram238_checked box27686_15_gram251_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
