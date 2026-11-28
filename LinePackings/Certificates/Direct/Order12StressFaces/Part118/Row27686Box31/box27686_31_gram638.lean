module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_31_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram637_left.bind (run row27686Orientation.signs 4 0x9831403191434371))).map Grid.toRows)
private def box27686_31_gram638_run0 : Option (Grid 12) := box27686_31_gram638_run0Rows.map Grid.ofRows
private theorem box27686_31_gram638_run0_eq : (box27686_31_gram637_left.bind (run row27686Orientation.signs 4 0x9831403191434371)) = box27686_31_gram638_run0 := by decide +kernel

private theorem box27686_31_gram638_run : box27686_31_gram637_left.bind (run row27686Orientation.signs 4 0x9831403191434371) = box27686_31_gram638_run0 :=
  box27686_31_gram638_run0_eq

private def box27686_31_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram638_run0 0 0 3 7 (-34710270311569) false).map Grid.toRows)
private def box27686_31_gram638_left : Option (Grid 12) := box27686_31_gram638_leftRows.map Grid.ofRows
private theorem box27686_31_gram638_left_eq : splitChild? row27686Orientation.signs box27686_31_gram638_run0 0 0 3 7 (-34710270311569) false = box27686_31_gram638_left := by decide +kernel

private def box27686_31_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram638_run0 0 0 3 7 (-34710270311569) true).map Grid.toRows)
private def box27686_31_gram638_right : Option (Grid 12) := box27686_31_gram638_rightRows.map Grid.ofRows
private theorem box27686_31_gram638_right_eq : splitChild? row27686Orientation.signs box27686_31_gram638_run0 0 0 3 7 (-34710270311569) true = box27686_31_gram638_right := by decide +kernel

private theorem box27686_31_gram639_run : box27686_31_gram638_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram638_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram638_left

private def box27686_31_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram638_left 0 0 1 10 (129777259054873) false).map Grid.toRows)
private def box27686_31_gram639_left : Option (Grid 12) := box27686_31_gram639_leftRows.map Grid.ofRows
private theorem box27686_31_gram639_left_eq : splitChild? row27686Orientation.signs box27686_31_gram638_left 0 0 1 10 (129777259054873) false = box27686_31_gram639_left := by decide +kernel

private def box27686_31_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram638_left 0 0 1 10 (129777259054873) true).map Grid.toRows)
private def box27686_31_gram639_right : Option (Grid 12) := box27686_31_gram639_rightRows.map Grid.ofRows
private theorem box27686_31_gram639_right_eq : splitChild? row27686Orientation.signs box27686_31_gram638_left 0 0 1 10 (129777259054873) true = box27686_31_gram639_right := by decide +kernel

private theorem box27686_31_gram640_run : box27686_31_gram639_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram639_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram639_left

private def box27686_31_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram639_left 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram640_left : Option (Grid 12) := box27686_31_gram640_leftRows.map Grid.ofRows
private theorem box27686_31_gram640_left_eq : splitChild? row27686Orientation.signs box27686_31_gram639_left 0 0 1 7 (-111152233181964) false = box27686_31_gram640_left := by decide +kernel

private def box27686_31_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram639_left 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram640_right : Option (Grid 12) := box27686_31_gram640_rightRows.map Grid.ofRows
private theorem box27686_31_gram640_right_eq : splitChild? row27686Orientation.signs box27686_31_gram639_left 0 0 1 7 (-111152233181964) true = box27686_31_gram640_right := by decide +kernel

private def box27686_31_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram640_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram641_run0 : Option (Grid 12) := box27686_31_gram641_run0Rows.map Grid.ofRows
private theorem box27686_31_gram641_run0_eq : (box27686_31_gram640_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram641_run0 := by decide +kernel

private theorem box27686_31_gram641_run : box27686_31_gram640_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram641_run0 :=
  box27686_31_gram641_run0_eq

def box27686_31_gram641 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram641_checked : box27686_31_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram641_run (by decide +kernel)

private def box27686_31_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram640_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram642_run0 : Option (Grid 12) := box27686_31_gram642_run0Rows.map Grid.ofRows
private theorem box27686_31_gram642_run0_eq : (box27686_31_gram640_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram642_run0 := by decide +kernel

private theorem box27686_31_gram642_run : box27686_31_gram640_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram642_run0 :=
  box27686_31_gram642_run0_eq

def box27686_31_gram642 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram642_checked : box27686_31_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram642_run (by decide +kernel)

def box27686_31_gram640 : Tree 12 := .split 0 0x0 1 7 (-111152233181964) box27686_31_gram641 box27686_31_gram642
private theorem box27686_31_gram640_checked : box27686_31_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram639_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram640_run box27686_31_gram640_left_eq box27686_31_gram640_right_eq box27686_31_gram641_checked box27686_31_gram642_checked

private theorem box27686_31_gram643_run : box27686_31_gram639_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram639_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram639_right

private def box27686_31_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram639_right 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram643_left : Option (Grid 12) := box27686_31_gram643_leftRows.map Grid.ofRows
private theorem box27686_31_gram643_left_eq : splitChild? row27686Orientation.signs box27686_31_gram639_right 0 0 1 7 (-111152233181964) false = box27686_31_gram643_left := by decide +kernel

private def box27686_31_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram639_right 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram643_right : Option (Grid 12) := box27686_31_gram643_rightRows.map Grid.ofRows
private theorem box27686_31_gram643_right_eq : splitChild? row27686Orientation.signs box27686_31_gram639_right 0 0 1 7 (-111152233181964) true = box27686_31_gram643_right := by decide +kernel

private def box27686_31_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram643_left.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram644_run0 : Option (Grid 12) := box27686_31_gram644_run0Rows.map Grid.ofRows
private theorem box27686_31_gram644_run0_eq : (box27686_31_gram643_left.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram644_run0 := by decide +kernel

private theorem box27686_31_gram644_run : box27686_31_gram643_left.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram644_run0 :=
  box27686_31_gram644_run0_eq

def box27686_31_gram644 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram644_checked : box27686_31_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram643_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram644_run (by decide +kernel)

private def box27686_31_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram643_right.bind (run row27686Orientation.signs 3 0x714343717341))).map Grid.toRows)
private def box27686_31_gram645_run0 : Option (Grid 12) := box27686_31_gram645_run0Rows.map Grid.ofRows
private theorem box27686_31_gram645_run0_eq : (box27686_31_gram643_right.bind (run row27686Orientation.signs 3 0x714343717341)) = box27686_31_gram645_run0 := by decide +kernel

private theorem box27686_31_gram645_run : box27686_31_gram643_right.bind (run row27686Orientation.signs 3 0x714343717341) = box27686_31_gram645_run0 :=
  box27686_31_gram645_run0_eq

def box27686_31_gram645 : Tree 12 := .close 3 0x714343717341
private theorem box27686_31_gram645_checked : box27686_31_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram645_run (by decide +kernel)

def box27686_31_gram643 : Tree 12 := .split 0 0x0 1 7 (-111152233181964) box27686_31_gram644 box27686_31_gram645
private theorem box27686_31_gram643_checked : box27686_31_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram643_run box27686_31_gram643_left_eq box27686_31_gram643_right_eq box27686_31_gram644_checked box27686_31_gram645_checked

def box27686_31_gram639 : Tree 12 := .split 0 0x0 1 10 (129777259054873) box27686_31_gram640 box27686_31_gram643
private theorem box27686_31_gram639_checked : box27686_31_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram638_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram639_run box27686_31_gram639_left_eq box27686_31_gram639_right_eq box27686_31_gram640_checked box27686_31_gram643_checked

private def box27686_31_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram638_right.bind (run row27686Orientation.signs 2 0x8493a073))).map Grid.toRows)
private def box27686_31_gram646_run0 : Option (Grid 12) := box27686_31_gram646_run0Rows.map Grid.ofRows
private theorem box27686_31_gram646_run0_eq : (box27686_31_gram638_right.bind (run row27686Orientation.signs 2 0x8493a073)) = box27686_31_gram646_run0 := by decide +kernel

private theorem box27686_31_gram646_run : box27686_31_gram638_right.bind (run row27686Orientation.signs 2 0x8493a073) = box27686_31_gram646_run0 :=
  box27686_31_gram646_run0_eq

private def box27686_31_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram646_run0 0 0 1 10 (129777259054873) false).map Grid.toRows)
private def box27686_31_gram646_left : Option (Grid 12) := box27686_31_gram646_leftRows.map Grid.ofRows
private theorem box27686_31_gram646_left_eq : splitChild? row27686Orientation.signs box27686_31_gram646_run0 0 0 1 10 (129777259054873) false = box27686_31_gram646_left := by decide +kernel

private def box27686_31_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram646_run0 0 0 1 10 (129777259054873) true).map Grid.toRows)
private def box27686_31_gram646_right : Option (Grid 12) := box27686_31_gram646_rightRows.map Grid.ofRows
private theorem box27686_31_gram646_right_eq : splitChild? row27686Orientation.signs box27686_31_gram646_run0 0 0 1 10 (129777259054873) true = box27686_31_gram646_right := by decide +kernel

private def box27686_31_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram646_left.bind (run row27686Orientation.signs 12 0xa940a983984080a380918471a341a04187a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram647_run0 : Option (Grid 12) := box27686_31_gram647_run0Rows.map Grid.ofRows
private theorem box27686_31_gram647_run0_eq : (box27686_31_gram646_left.bind (run row27686Orientation.signs 12 0xa940a983984080a380918471a341a04187a375a1a471a371)) = box27686_31_gram647_run0 := by decide +kernel

private theorem box27686_31_gram647_run : box27686_31_gram646_left.bind (run row27686Orientation.signs 12 0xa940a983984080a380918471a341a04187a375a1a471a371) = box27686_31_gram647_run0 :=
  box27686_31_gram647_run0_eq

private def box27686_31_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram647_run0 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram647_left : Option (Grid 12) := box27686_31_gram647_leftRows.map Grid.ofRows
private theorem box27686_31_gram647_left_eq : splitChild? row27686Orientation.signs box27686_31_gram647_run0 0 0 1 7 (-111152233181964) false = box27686_31_gram647_left := by decide +kernel

private def box27686_31_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram647_run0 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram647_right : Option (Grid 12) := box27686_31_gram647_rightRows.map Grid.ofRows
private theorem box27686_31_gram647_right_eq : splitChild? row27686Orientation.signs box27686_31_gram647_run0 0 0 1 7 (-111152233181964) true = box27686_31_gram647_right := by decide +kernel

private def box27686_31_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram647_left.bind (run row27686Orientation.signs 10 0x73a887939873a341974097a387a3a471a3717031))).map Grid.toRows)
private def box27686_31_gram648_run0 : Option (Grid 12) := box27686_31_gram648_run0Rows.map Grid.ofRows
private theorem box27686_31_gram648_run0_eq : (box27686_31_gram647_left.bind (run row27686Orientation.signs 10 0x73a887939873a341974097a387a3a471a3717031)) = box27686_31_gram648_run0 := by decide +kernel

private theorem box27686_31_gram648_run : box27686_31_gram647_left.bind (run row27686Orientation.signs 10 0x73a887939873a341974097a387a3a471a3717031) = box27686_31_gram648_run0 :=
  box27686_31_gram648_run0_eq

def box27686_31_gram648 : Tree 12 := .close 10 0x73a887939873a341974097a387a3a471a3717031
private theorem box27686_31_gram648_checked : box27686_31_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram648_run (by decide +kernel)

private def box27686_31_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram647_right.bind (run row27686Orientation.signs 32 0x85b995b8b57395738573b7818571b3a9b1988793b193987391738173a9409740b398b79497a387a390a38793a983987353717051a341a041504150314031974097a387a375a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram649_run0 : Option (Grid 12) := box27686_31_gram649_run0Rows.map Grid.ofRows
private theorem box27686_31_gram649_run0_eq : (box27686_31_gram647_right.bind (run row27686Orientation.signs 32 0x85b995b8b57395738573b7818571b3a9b1988793b193987391738173a9409740b398b79497a387a390a38793a983987353717051a341a041504150314031974097a387a375a154a1a471a371537143717031)) = box27686_31_gram649_run0 := by decide +kernel

private def box27686_31_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram649_run0.bind (run row27686Orientation.signs 9 0x85b995b8b57395738573b7818571b3a9b198))).map Grid.toRows)
private def box27686_31_gram649_run32 : Option (Grid 12) := box27686_31_gram649_run32Rows.map Grid.ofRows
private theorem box27686_31_gram649_run32_eq : (box27686_31_gram649_run0.bind (run row27686Orientation.signs 9 0x85b995b8b57395738573b7818571b3a9b198)) = box27686_31_gram649_run32 := by decide +kernel

private theorem box27686_31_gram649_run : box27686_31_gram647_right.bind (run row27686Orientation.signs 41 0x85b995b8b57395738573b7818571b3a9b1988793b193987391738173a9409740b398b79497a387a390a38793a983987353717051a341a041504150314031974097a387a375a154a1a471a371537143717031) = box27686_31_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x85b995b8b57395738573b7818571b3a9b1988793b193987391738173a9409740b398b79497a387a390a38793a983987353717051a341a041504150314031974097a387a375a154a1a471a371537143717031 box27686_31_gram649_run0_eq (box27686_31_gram649_run32_eq)

def box27686_31_gram649 : Tree 12 := .close 41 0x85b995b8b57395738573b7818571b3a9b1988793b193987391738173a9409740b398b79497a387a390a38793a983987353717051a341a041504150314031974097a387a375a154a1a471a371537143717031
private theorem box27686_31_gram649_checked : box27686_31_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram649_run (by decide +kernel)

def box27686_31_gram647 : Tree 12 := .split 12 0xa940a983984080a380918471a341a04187a375a1a471a371 1 7 (-111152233181964) box27686_31_gram648 box27686_31_gram649
private theorem box27686_31_gram647_checked : box27686_31_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram646_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram647_run box27686_31_gram647_left_eq box27686_31_gram647_right_eq box27686_31_gram648_checked box27686_31_gram649_checked

private def box27686_31_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram646_right.bind (run row27686Orientation.signs 8 0x984080a380918471a04187a3a471a371))).map Grid.toRows)
private def box27686_31_gram650_run0 : Option (Grid 12) := box27686_31_gram650_run0Rows.map Grid.ofRows
private theorem box27686_31_gram650_run0_eq : (box27686_31_gram646_right.bind (run row27686Orientation.signs 8 0x984080a380918471a04187a3a471a371)) = box27686_31_gram650_run0 := by decide +kernel

private theorem box27686_31_gram650_run : box27686_31_gram646_right.bind (run row27686Orientation.signs 8 0x984080a380918471a04187a3a471a371) = box27686_31_gram650_run0 :=
  box27686_31_gram650_run0_eq

private def box27686_31_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram650_run0 0 0 1 7 (-111152233181964) false).map Grid.toRows)
private def box27686_31_gram650_left : Option (Grid 12) := box27686_31_gram650_leftRows.map Grid.ofRows
private theorem box27686_31_gram650_left_eq : splitChild? row27686Orientation.signs box27686_31_gram650_run0 0 0 1 7 (-111152233181964) false = box27686_31_gram650_left := by decide +kernel

private def box27686_31_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram650_run0 0 0 1 7 (-111152233181964) true).map Grid.toRows)
private def box27686_31_gram650_right : Option (Grid 12) := box27686_31_gram650_rightRows.map Grid.ofRows
private theorem box27686_31_gram650_right_eq : splitChild? row27686Orientation.signs box27686_31_gram650_run0 0 0 1 7 (-111152233181964) true = box27686_31_gram650_right := by decide +kernel

private def box27686_31_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram650_left.bind (run row27686Orientation.signs 32 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793b193987391738173a9409740b398b79497a387a390a38793a983987352735371a341a04140313270a94098409740a983904375a1a4718471a371437197317031))).map Grid.toRows)
private def box27686_31_gram651_run0 : Option (Grid 12) := box27686_31_gram651_run0Rows.map Grid.ofRows
private theorem box27686_31_gram651_run0_eq : (box27686_31_gram650_left.bind (run row27686Orientation.signs 32 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793b193987391738173a9409740b398b79497a387a390a38793a983987352735371a341a04140313270a94098409740a983904375a1a4718471a371437197317031)) = box27686_31_gram651_run0 := by decide +kernel

private def box27686_31_gram651_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram651_run0.bind (run row27686Orientation.signs 21 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793))).map Grid.toRows)
private def box27686_31_gram651_run32 : Option (Grid 12) := box27686_31_gram651_run32Rows.map Grid.ofRows
private theorem box27686_31_gram651_run32_eq : (box27686_31_gram651_run0.bind (run row27686Orientation.signs 21 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793)) = box27686_31_gram651_run32 := by decide +kernel

private theorem box27686_31_gram651_run : box27686_31_gram650_left.bind (run row27686Orientation.signs 53 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793b193987391738173a9409740b398b79497a387a390a38793a983987352735371a341a04140313270a94098409740a983904375a1a4718471a371437197317031) = box27686_31_gram651_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793b193987391738173a9409740b398b79497a387a390a38793a983987352735371a341a04140313270a94098409740a983904375a1a4718471a371437197317031 box27686_31_gram651_run0_eq (box27686_31_gram651_run32_eq)

def box27686_31_gram651 : Tree 12 := .close 53 0xb753b7919140b3a9a9b8b1a5ba93b793b573b732b7a8b375b265b783b573ba81b781b3a9b398b1988793b193987391738173a9409740b398b79497a387a390a38793a983987352735371a341a04140313270a94098409740a983904375a1a4718471a371437197317031
private theorem box27686_31_gram651_checked : box27686_31_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram650_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram651_run (by decide +kernel)

private def box27686_31_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram650_right.bind (run row27686Orientation.signs 32 0x9140908380919140908380916320b3988793987391736052973150319740914087a380a3879352735371a341a041403132709740904375a1a471a371437197317031))).map Grid.toRows)
private def box27686_31_gram652_run0 : Option (Grid 12) := box27686_31_gram652_run0Rows.map Grid.ofRows
private theorem box27686_31_gram652_run0_eq : (box27686_31_gram650_right.bind (run row27686Orientation.signs 32 0x9140908380919140908380916320b3988793987391736052973150319740914087a380a3879352735371a341a041403132709740904375a1a471a371437197317031)) = box27686_31_gram652_run0 := by decide +kernel

private def box27686_31_gram652_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram652_run0.bind (run row27686Orientation.signs 1 0x9140))).map Grid.toRows)
private def box27686_31_gram652_run32 : Option (Grid 12) := box27686_31_gram652_run32Rows.map Grid.ofRows
private theorem box27686_31_gram652_run32_eq : (box27686_31_gram652_run0.bind (run row27686Orientation.signs 1 0x9140)) = box27686_31_gram652_run32 := by decide +kernel

private theorem box27686_31_gram652_run : box27686_31_gram650_right.bind (run row27686Orientation.signs 33 0x9140908380919140908380916320b3988793987391736052973150319740914087a380a3879352735371a341a041403132709740904375a1a471a371437197317031) = box27686_31_gram652_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9140908380919140908380916320b3988793987391736052973150319740914087a380a3879352735371a341a041403132709740904375a1a471a371437197317031 box27686_31_gram652_run0_eq (box27686_31_gram652_run32_eq)

private def box27686_31_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram652_run32 0 0 3 7 (-29669602041820) false).map Grid.toRows)
private def box27686_31_gram652_left : Option (Grid 12) := box27686_31_gram652_leftRows.map Grid.ofRows
private theorem box27686_31_gram652_left_eq : splitChild? row27686Orientation.signs box27686_31_gram652_run32 0 0 3 7 (-29669602041820) false = box27686_31_gram652_left := by decide +kernel

private def box27686_31_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram652_run32 0 0 3 7 (-29669602041820) true).map Grid.toRows)
private def box27686_31_gram652_right : Option (Grid 12) := box27686_31_gram652_rightRows.map Grid.ofRows
private theorem box27686_31_gram652_right_eq : splitChild? row27686Orientation.signs box27686_31_gram652_run32 0 0 3 7 (-29669602041820) true = box27686_31_gram652_right := by decide +kernel

private def box27686_31_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram652_left.bind (run row27686Orientation.signs 32 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8b39861a52173a65376539043635260527632ba815031403163213270b19887a38793b193b7839873a273927352739173817321736352a3715371437170313270))).map Grid.toRows)
private def box27686_31_gram653_run0 : Option (Grid 12) := box27686_31_gram653_run0Rows.map Grid.ofRows
private theorem box27686_31_gram653_run0_eq : (box27686_31_gram652_left.bind (run row27686Orientation.signs 32 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8b39861a52173a65376539043635260527632ba815031403163213270b19887a38793b193b7839873a273927352739173817321736352a3715371437170313270)) = box27686_31_gram653_run0 := by decide +kernel

private def box27686_31_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram653_run0.bind (run row27686Orientation.signs 16 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8))).map Grid.toRows)
private def box27686_31_gram653_run32 : Option (Grid 12) := box27686_31_gram653_run32Rows.map Grid.ofRows
private theorem box27686_31_gram653_run32_eq : (box27686_31_gram653_run0.bind (run row27686Orientation.signs 16 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8)) = box27686_31_gram653_run32 := by decide +kernel

private theorem box27686_31_gram653_run : box27686_31_gram652_left.bind (run row27686Orientation.signs 48 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8b39861a52173a65376539043635260527632ba815031403163213270b19887a38793b193b7839873a273927352739173817321736352a3715371437170313270) = box27686_31_gram653_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8b39861a52173a65376539043635260527632ba815031403163213270b19887a38793b193b7839873a273927352739173817321736352a3715371437170313270 box27686_31_gram653_run0_eq (box27686_31_gram653_run32_eq)

def box27686_31_gram653 : Tree 12 := .close 48 0x985385b995b698739673b5739573857197319621632192a09670a9409740b7a8b39861a52173a65376539043635260527632ba815031403163213270b19887a38793b193b7839873a273927352739173817321736352a3715371437170313270
private theorem box27686_31_gram653_checked : box27686_31_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram653_run (by decide +kernel)

private def box27686_31_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram652_right.bind (run row27686Orientation.signs 32 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a65376536352605276328091b7a8b3989873a27392735273917321736352ba81b78132709740b19887a38793b193a9839873527391738173a3716371537170313270))).map Grid.toRows)
private def box27686_31_gram654_run0 : Option (Grid 12) := box27686_31_gram654_run0Rows.map Grid.ofRows
private theorem box27686_31_gram654_run0_eq : (box27686_31_gram652_right.bind (run row27686Orientation.signs 32 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a65376536352605276328091b7a8b3989873a27392735273917321736352ba81b78132709740b19887a38793b193a9839873527391738173a3716371537170313270)) = box27686_31_gram654_run0 := by decide +kernel

private def box27686_31_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram654_run0.bind (run row27686Orientation.signs 19 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a653))).map Grid.toRows)
private def box27686_31_gram654_run32 : Option (Grid 12) := box27686_31_gram654_run32Rows.map Grid.ofRows
private theorem box27686_31_gram654_run32_eq : (box27686_31_gram654_run0.bind (run row27686Orientation.signs 19 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a653)) = box27686_31_gram654_run32 := by decide +kernel

private theorem box27686_31_gram654_run : box27686_31_gram652_right.bind (run row27686Orientation.signs 51 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a65376536352605276328091b7a8b3989873a27392735273917321736352ba81b78132709740b19887a38793b193a9839873527391738173a3716371537170313270) = box27686_31_gram654_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a65376536352605276328091b7a8b3989873a27392735273917321736352ba81b78132709740b19887a38793b193a9839873527391738173a3716371537170313270 box27686_31_gram654_run0_eq (box27686_31_gram654_run32_eq)

def box27686_31_gram654 : Tree 12 := .close 51 0x536263b9b3a9a9b8b375ba93b7939673b352962192a09670a94061a5b2659083b5738073a65376536352605276328091b7a8b3989873a27392735273917321736352ba81b78132709740b19887a38793b193a9839873527391738173a3716371537170313270
private theorem box27686_31_gram654_checked : box27686_31_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram654_run (by decide +kernel)

def box27686_31_gram652 : Tree 12 := .split 33 0x9140908380919140908380916320b3988793987391736052973150319740914087a380a3879352735371a341a041403132709740904375a1a471a371437197317031 3 7 (-29669602041820) box27686_31_gram653 box27686_31_gram654
private theorem box27686_31_gram652_checked : box27686_31_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram652_run box27686_31_gram652_left_eq box27686_31_gram652_right_eq box27686_31_gram653_checked box27686_31_gram654_checked

def box27686_31_gram650 : Tree 12 := .split 8 0x984080a380918471a04187a3a471a371 1 7 (-111152233181964) box27686_31_gram651 box27686_31_gram652
private theorem box27686_31_gram650_checked : box27686_31_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram646_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram650_run box27686_31_gram650_left_eq box27686_31_gram650_right_eq box27686_31_gram651_checked box27686_31_gram652_checked

def box27686_31_gram646 : Tree 12 := .split 2 0x8493a073 1 10 (129777259054873) box27686_31_gram647 box27686_31_gram650
private theorem box27686_31_gram646_checked : box27686_31_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram646_run box27686_31_gram646_left_eq box27686_31_gram646_right_eq box27686_31_gram647_checked box27686_31_gram650_checked

def box27686_31_gram638 : Tree 12 := .split 4 0x9831403191434371 3 7 (-34710270311569) box27686_31_gram639 box27686_31_gram646
theorem box27686_31_gram638_checked : box27686_31_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram637_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram638_run box27686_31_gram638_left_eq box27686_31_gram638_right_eq box27686_31_gram639_checked box27686_31_gram646_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
