module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box07.Bounds

/-! # Gram checks for row 27686 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_7_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram649_left.bind (run row27686Orientation.signs 9 0x403192304371a94195414375a47154717031))).map Grid.toRows)
private def box27686_7_gram650_run0 : Option (Grid 12) := box27686_7_gram650_run0Rows.map Grid.ofRows
private theorem box27686_7_gram650_run0_eq : (box27686_7_gram649_left.bind (run row27686Orientation.signs 9 0x403192304371a94195414375a47154717031)) = box27686_7_gram650_run0 := by decide +kernel

private theorem box27686_7_gram650_run : box27686_7_gram649_left.bind (run row27686Orientation.signs 9 0x403192304371a94195414375a47154717031) = box27686_7_gram650_run0 :=
  box27686_7_gram650_run0_eq

private def box27686_7_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram650_run0 0 0 1 10 (134803401766387) false).map Grid.toRows)
private def box27686_7_gram650_left : Option (Grid 12) := box27686_7_gram650_leftRows.map Grid.ofRows
private theorem box27686_7_gram650_left_eq : splitChild? row27686Orientation.signs box27686_7_gram650_run0 0 0 1 10 (134803401766387) false = box27686_7_gram650_left := by decide +kernel

private def box27686_7_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram650_run0 0 0 1 10 (134803401766387) true).map Grid.toRows)
private def box27686_7_gram650_right : Option (Grid 12) := box27686_7_gram650_rightRows.map Grid.ofRows
private theorem box27686_7_gram650_right_eq : splitChild? row27686Orientation.signs box27686_7_gram650_run0 0 0 1 10 (134803401766387) true = box27686_7_gram650_right := by decide +kernel

private def box27686_7_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram650_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471))).map Grid.toRows)
private def box27686_7_gram651_run0 : Option (Grid 12) := box27686_7_gram651_run0Rows.map Grid.ofRows
private theorem box27686_7_gram651_run0_eq : (box27686_7_gram650_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471)) = box27686_7_gram651_run0 := by decide +kernel

private theorem box27686_7_gram651_run : box27686_7_gram650_left.bind (run row27686Orientation.signs 4 0xa051507375a1a471) = box27686_7_gram651_run0 :=
  box27686_7_gram651_run0_eq

private def box27686_7_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram651_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram651_left : Option (Grid 12) := box27686_7_gram651_leftRows.map Grid.ofRows
private theorem box27686_7_gram651_left_eq : splitChild? row27686Orientation.signs box27686_7_gram651_run0 0 0 3 7 (24322323144044) false = box27686_7_gram651_left := by decide +kernel

private def box27686_7_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram651_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram651_right : Option (Grid 12) := box27686_7_gram651_rightRows.map Grid.ofRows
private theorem box27686_7_gram651_right_eq : splitChild? row27686Orientation.signs box27686_7_gram651_run0 0 0 3 7 (24322323144044) true = box27686_7_gram651_right := by decide +kernel

private theorem box27686_7_gram652_run : box27686_7_gram651_left.bind (run row27686Orientation.signs 0 0x0) = box27686_7_gram651_left :=
  run_from_zero row27686Orientation.signs 0 box27686_7_gram651_left

private def box27686_7_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram651_left 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram652_left : Option (Grid 12) := box27686_7_gram652_leftRows.map Grid.ofRows
private theorem box27686_7_gram652_left_eq : splitChild? row27686Orientation.signs box27686_7_gram651_left 0 0 1 7 (-99572289266461) false = box27686_7_gram652_left := by decide +kernel

private def box27686_7_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram651_left 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram652_right : Option (Grid 12) := box27686_7_gram652_rightRows.map Grid.ofRows
private theorem box27686_7_gram652_right_eq : splitChild? row27686Orientation.signs box27686_7_gram651_left 0 0 1 7 (-99572289266461) true = box27686_7_gram652_right := by decide +kernel

private def box27686_7_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram652_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_7_gram653_run0 : Option (Grid 12) := box27686_7_gram653_run0Rows.map Grid.ofRows
private theorem box27686_7_gram653_run0_eq : (box27686_7_gram652_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031)) = box27686_7_gram653_run0 := by decide +kernel

private theorem box27686_7_gram653_run : box27686_7_gram652_left.bind (run row27686Orientation.signs 12 0xa094a983a3414031981080a3a0739143a471a37143717031) = box27686_7_gram653_run0 :=
  box27686_7_gram653_run0_eq

def box27686_7_gram653 : Tree 12 := .close 12 0xa094a983a3414031981080a3a0739143a471a37143717031
private theorem box27686_7_gram653_checked : box27686_7_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram653_run (by decide +kernel)

private def box27686_7_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram652_right.bind (run row27686Orientation.signs 23 0x40a880a4a0948493a983a0738073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_7_gram654_run0 : Option (Grid 12) := box27686_7_gram654_run0Rows.map Grid.ofRows
private theorem box27686_7_gram654_run0_eq : (box27686_7_gram652_right.bind (run row27686Orientation.signs 23 0x40a880a4a0948493a983a0738073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031)) = box27686_7_gram654_run0 := by decide +kernel

private theorem box27686_7_gram654_run : box27686_7_gram652_right.bind (run row27686Orientation.signs 23 0x40a880a4a0948493a983a0738073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031) = box27686_7_gram654_run0 :=
  box27686_7_gram654_run0_eq

def box27686_7_gram654 : Tree 12 := .close 23 0x40a880a4a0948493a983a0738073809198718471a3419731403184a0843087a380a3a0739143a471a37143717031
private theorem box27686_7_gram654_checked : box27686_7_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram652_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram654_run (by decide +kernel)

def box27686_7_gram652 : Tree 12 := .split 0 0x0 1 7 (-99572289266461) box27686_7_gram653 box27686_7_gram654
private theorem box27686_7_gram652_checked : box27686_7_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram652_run box27686_7_gram652_left_eq box27686_7_gram652_right_eq box27686_7_gram653_checked box27686_7_gram654_checked

private def box27686_7_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram651_right.bind (run row27686Orientation.signs 15 0x9840849398719740843080739741914087a3a34140319143a37143717031))).map Grid.toRows)
private def box27686_7_gram655_run0 : Option (Grid 12) := box27686_7_gram655_run0Rows.map Grid.ofRows
private theorem box27686_7_gram655_run0_eq : (box27686_7_gram651_right.bind (run row27686Orientation.signs 15 0x9840849398719740843080739741914087a3a34140319143a37143717031)) = box27686_7_gram655_run0 := by decide +kernel

private theorem box27686_7_gram655_run : box27686_7_gram651_right.bind (run row27686Orientation.signs 15 0x9840849398719740843080739741914087a3a34140319143a37143717031) = box27686_7_gram655_run0 :=
  box27686_7_gram655_run0_eq

private def box27686_7_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram655_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram655_left : Option (Grid 12) := box27686_7_gram655_leftRows.map Grid.ofRows
private theorem box27686_7_gram655_left_eq : splitChild? row27686Orientation.signs box27686_7_gram655_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram655_left := by decide +kernel

private def box27686_7_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram655_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram655_right : Option (Grid 12) := box27686_7_gram655_rightRows.map Grid.ofRows
private theorem box27686_7_gram655_right_eq : splitChild? row27686Orientation.signs box27686_7_gram655_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram655_right := by decide +kernel

private def box27686_7_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram655_left.bind (run row27686Orientation.signs 12 0xa983a34198a0a490a940a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_7_gram656_run0 : Option (Grid 12) := box27686_7_gram656_run0Rows.map Grid.ofRows
private theorem box27686_7_gram656_run0_eq : (box27686_7_gram655_left.bind (run row27686Orientation.signs 12 0xa983a34198a0a490a940a983a0738073a471a37143717031)) = box27686_7_gram656_run0 := by decide +kernel

private theorem box27686_7_gram656_run : box27686_7_gram655_left.bind (run row27686Orientation.signs 12 0xa983a34198a0a490a940a983a0738073a471a37143717031) = box27686_7_gram656_run0 :=
  box27686_7_gram656_run0_eq

def box27686_7_gram656 : Tree 12 := .close 12 0xa983a34198a0a490a940a983a0738073a471a37143717031
private theorem box27686_7_gram656_checked : box27686_7_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram655_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram656_run (by decide +kernel)

private def box27686_7_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram655_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a07380739871a34187a3a471a37143717031))).map Grid.toRows)
private def box27686_7_gram657_run0 : Option (Grid 12) := box27686_7_gram657_run0Rows.map Grid.ofRows
private theorem box27686_7_gram657_run0_eq : (box27686_7_gram655_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a07380739871a34187a3a471a37143717031)) = box27686_7_gram657_run0 := by decide +kernel

private theorem box27686_7_gram657_run : box27686_7_gram655_right.bind (run row27686Orientation.signs 14 0xa094a0848493a9839873a07380739871a34187a3a471a37143717031) = box27686_7_gram657_run0 :=
  box27686_7_gram657_run0_eq

def box27686_7_gram657 : Tree 12 := .close 14 0xa094a0848493a9839873a07380739871a34187a3a471a37143717031
private theorem box27686_7_gram657_checked : box27686_7_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram655_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram657_run (by decide +kernel)

def box27686_7_gram655 : Tree 12 := .split 15 0x9840849398719740843080739741914087a3a34140319143a37143717031 1 7 (-99572289266461) box27686_7_gram656 box27686_7_gram657
private theorem box27686_7_gram655_checked : box27686_7_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram651_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram655_run box27686_7_gram655_left_eq box27686_7_gram655_right_eq box27686_7_gram656_checked box27686_7_gram657_checked

def box27686_7_gram651 : Tree 12 := .split 4 0xa051507375a1a471 3 7 (24322323144044) box27686_7_gram652 box27686_7_gram655
private theorem box27686_7_gram651_checked : box27686_7_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram651_run box27686_7_gram651_left_eq box27686_7_gram651_right_eq box27686_7_gram652_checked box27686_7_gram655_checked

private def box27686_7_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram650_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_7_gram658_run0 : Option (Grid 12) := box27686_7_gram658_run0Rows.map Grid.ofRows
private theorem box27686_7_gram658_run0_eq : (box27686_7_gram650_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_7_gram658_run0 := by decide +kernel

private theorem box27686_7_gram658_run : box27686_7_gram650_right.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_7_gram658_run0 :=
  box27686_7_gram658_run0_eq

private def box27686_7_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram658_run0 0 0 3 7 (24322323144044) false).map Grid.toRows)
private def box27686_7_gram658_left : Option (Grid 12) := box27686_7_gram658_leftRows.map Grid.ofRows
private theorem box27686_7_gram658_left_eq : splitChild? row27686Orientation.signs box27686_7_gram658_run0 0 0 3 7 (24322323144044) false = box27686_7_gram658_left := by decide +kernel

private def box27686_7_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram658_run0 0 0 3 7 (24322323144044) true).map Grid.toRows)
private def box27686_7_gram658_right : Option (Grid 12) := box27686_7_gram658_rightRows.map Grid.ofRows
private theorem box27686_7_gram658_right_eq : splitChild? row27686Orientation.signs box27686_7_gram658_run0 0 0 3 7 (24322323144044) true = box27686_7_gram658_right := by decide +kernel

private def box27686_7_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram658_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_7_gram659_run0 : Option (Grid 12) := box27686_7_gram659_run0Rows.map Grid.ofRows
private theorem box27686_7_gram659_run0_eq : (box27686_7_gram658_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_7_gram659_run0 := by decide +kernel

private theorem box27686_7_gram659_run : box27686_7_gram658_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_7_gram659_run0 :=
  box27686_7_gram659_run0_eq

private def box27686_7_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram659_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram659_left : Option (Grid 12) := box27686_7_gram659_leftRows.map Grid.ofRows
private theorem box27686_7_gram659_left_eq : splitChild? row27686Orientation.signs box27686_7_gram659_run0 0 0 1 10 (146547105933030) false = box27686_7_gram659_left := by decide +kernel

private def box27686_7_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram659_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram659_right : Option (Grid 12) := box27686_7_gram659_rightRows.map Grid.ofRows
private theorem box27686_7_gram659_right_eq : splitChild? row27686Orientation.signs box27686_7_gram659_run0 0 0 1 10 (146547105933030) true = box27686_7_gram659_right := by decide +kernel

private def box27686_7_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram659_left.bind (run row27686Orientation.signs 5 0xa940a073a471a051a341))).map Grid.toRows)
private def box27686_7_gram660_run0 : Option (Grid 12) := box27686_7_gram660_run0Rows.map Grid.ofRows
private theorem box27686_7_gram660_run0_eq : (box27686_7_gram659_left.bind (run row27686Orientation.signs 5 0xa940a073a471a051a341)) = box27686_7_gram660_run0 := by decide +kernel

private theorem box27686_7_gram660_run : box27686_7_gram659_left.bind (run row27686Orientation.signs 5 0xa940a073a471a051a341) = box27686_7_gram660_run0 :=
  box27686_7_gram660_run0_eq

private def box27686_7_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram660_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram660_left : Option (Grid 12) := box27686_7_gram660_leftRows.map Grid.ofRows
private theorem box27686_7_gram660_left_eq : splitChild? row27686Orientation.signs box27686_7_gram660_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram660_left := by decide +kernel

private def box27686_7_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram660_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram660_right : Option (Grid 12) := box27686_7_gram660_rightRows.map Grid.ofRows
private theorem box27686_7_gram660_right_eq : splitChild? row27686Orientation.signs box27686_7_gram660_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram660_right := by decide +kernel

private def box27686_7_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram660_left.bind (run row27686Orientation.signs 11 0xa094a983a341a0414031981080a39143a471a3714371))).map Grid.toRows)
private def box27686_7_gram661_run0 : Option (Grid 12) := box27686_7_gram661_run0Rows.map Grid.ofRows
private theorem box27686_7_gram661_run0_eq : (box27686_7_gram660_left.bind (run row27686Orientation.signs 11 0xa094a983a341a0414031981080a39143a471a3714371)) = box27686_7_gram661_run0 := by decide +kernel

private theorem box27686_7_gram661_run : box27686_7_gram660_left.bind (run row27686Orientation.signs 11 0xa094a983a341a0414031981080a39143a471a3714371) = box27686_7_gram661_run0 :=
  box27686_7_gram661_run0_eq

def box27686_7_gram661 : Tree 12 := .close 11 0xa094a983a341a0414031981080a39143a471a3714371
private theorem box27686_7_gram661_checked : box27686_7_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram661_run (by decide +kernel)

private def box27686_7_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram660_right.bind (run row27686Orientation.signs 32 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4a094a084917490a38493a98397839873a2735273a0738073765363728091987184715371a34140313270a940974084a797a387a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram662_run0 : Option (Grid 12) := box27686_7_gram662_run0Rows.map Grid.ofRows
private theorem box27686_7_gram662_run0_eq : (box27686_7_gram660_right.bind (run row27686Orientation.signs 32 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4a094a084917490a38493a98397839873a2735273a0738073765363728091987184715371a34140313270a940974084a797a387a3914375a1a471a37143717031)) = box27686_7_gram662_run0 := by decide +kernel

private def box27686_7_gram662_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram662_run0.bind (run row27686Orientation.signs 29 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4))).map Grid.toRows)
private def box27686_7_gram662_run32 : Option (Grid 12) := box27686_7_gram662_run32Rows.map Grid.ofRows
private theorem box27686_7_gram662_run32_eq : (box27686_7_gram662_run0.bind (run row27686Orientation.signs 29 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4)) = box27686_7_gram662_run32 := by decide +kernel

private theorem box27686_7_gram662_run : box27686_7_gram660_right.bind (run row27686Orientation.signs 61 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4a094a084917490a38493a98397839873a2735273a0738073765363728091987184715371a34140313270a940974084a797a387a3914375a1a471a37143717031) = box27686_7_gram662_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4a094a084917490a38493a98397839873a2735273a0738073765363728091987184715371a34140313270a940974084a797a387a3914375a1a471a37143717031 box27686_7_gram662_run0_eq (box27686_7_gram662_run32_eq)

def box27686_7_gram662 : Tree 12 := .close 61 0xa37663a5a6957695a68595a485a4a98396738573769296729562635254a1957185718741a34184a092a032a0a490a940974063b9b3a9b39890a4a094a084917490a38493a98397839873a2735273a0738073765363728091987184715371a34140313270a940974084a797a387a3914375a1a471a37143717031
private theorem box27686_7_gram662_checked : box27686_7_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram662_run (by decide +kernel)

def box27686_7_gram660 : Tree 12 := .split 5 0xa940a073a471a051a341 1 7 (-99572289266461) box27686_7_gram661 box27686_7_gram662
private theorem box27686_7_gram660_checked : box27686_7_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram660_run box27686_7_gram660_left_eq box27686_7_gram660_right_eq box27686_7_gram661_checked box27686_7_gram662_checked

private def box27686_7_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram659_right.bind (run row27686Orientation.signs 7 0x98a387a3a051a341a94075a1a471))).map Grid.toRows)
private def box27686_7_gram663_run0 : Option (Grid 12) := box27686_7_gram663_run0Rows.map Grid.ofRows
private theorem box27686_7_gram663_run0_eq : (box27686_7_gram659_right.bind (run row27686Orientation.signs 7 0x98a387a3a051a341a94075a1a471)) = box27686_7_gram663_run0 := by decide +kernel

private theorem box27686_7_gram663_run : box27686_7_gram659_right.bind (run row27686Orientation.signs 7 0x98a387a3a051a341a94075a1a471) = box27686_7_gram663_run0 :=
  box27686_7_gram663_run0_eq

private def box27686_7_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram663_run0 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram663_left : Option (Grid 12) := box27686_7_gram663_leftRows.map Grid.ofRows
private theorem box27686_7_gram663_left_eq : splitChild? row27686Orientation.signs box27686_7_gram663_run0 0 0 1 7 (-99572289266461) false = box27686_7_gram663_left := by decide +kernel

private def box27686_7_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram663_run0 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram663_right : Option (Grid 12) := box27686_7_gram663_rightRows.map Grid.ofRows
private theorem box27686_7_gram663_right_eq : splitChild? row27686Orientation.signs box27686_7_gram663_run0 0 0 1 7 (-99572289266461) true = box27686_7_gram663_right := by decide +kernel

private def box27686_7_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram663_left.bind (run row27686Orientation.signs 32 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490a9409740b398b794917497a387a390a3a9839873a273a051a3415031403198a03270a9409740981097a387a3a983a0738073914375a1a471a371537143717031))).map Grid.toRows)
private def box27686_7_gram664_run0 : Option (Grid 12) := box27686_7_gram664_run0Rows.map Grid.ofRows
private theorem box27686_7_gram664_run0_eq : (box27686_7_gram663_left.bind (run row27686Orientation.signs 32 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490a9409740b398b794917497a387a390a3a9839873a273a051a3415031403198a03270a9409740981097a387a3a983a0738073914375a1a471a371537143717031)) = box27686_7_gram664_run0 := by decide +kernel

private def box27686_7_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram664_run0.bind (run row27686Orientation.signs 23 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490))).map Grid.toRows)
private def box27686_7_gram664_run32 : Option (Grid 12) := box27686_7_gram664_run32Rows.map Grid.ofRows
private theorem box27686_7_gram664_run32_eq : (box27686_7_gram664_run0.bind (run row27686Orientation.signs 23 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490)) = box27686_7_gram664_run32 := by decide +kernel

private theorem box27686_7_gram664_run : box27686_7_gram663_left.bind (run row27686Orientation.signs 55 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490a9409740b398b794917497a387a390a3a9839873a273a051a3415031403198a03270a9409740981097a387a3a983a0738073914375a1a471a371537143717031) = box27686_7_gram664_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490a9409740b398b794917497a387a390a3a9839873a273a051a3415031403198a03270a9409740981097a387a3a983a0738073914375a1a471a371537143717031 box27686_7_gram664_run0_eq (box27686_7_gram664_run32_eq)

def box27686_7_gram664 : Tree 12 := .close 55 0xb573b753b732b78132a0b3a9b198b265b794917497a38793b1938193a9839873b57352739173b792a34192a0a490a9409740b398b794917497a387a390a3a9839873a273a051a3415031403198a03270a9409740981097a387a3a983a0738073914375a1a471a371537143717031
private theorem box27686_7_gram664_checked : box27686_7_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram663_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram664_run (by decide +kernel)

private def box27686_7_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram663_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a597a392a390a38793a983a0515031a621a9409840974087a38493a273527321738073637284715371a3414031327084a761a5a67597a375a1a471a37143717031))).map Grid.toRows)
private def box27686_7_gram665_run0 : Option (Grid 12) := box27686_7_gram665_run0Rows.map Grid.ofRows
private theorem box27686_7_gram665_run0_eq : (box27686_7_gram663_right.bind (run row27686Orientation.signs 32 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a597a392a390a38793a983a0515031a621a9409840974087a38493a273527321738073637284715371a3414031327084a761a5a67597a375a1a471a37143717031)) = box27686_7_gram665_run0 := by decide +kernel

private def box27686_7_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram665_run0.bind (run row27686Orientation.signs 24 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a5))).map Grid.toRows)
private def box27686_7_gram665_run32 : Option (Grid 12) := box27686_7_gram665_run32Rows.map Grid.ofRows
private theorem box27686_7_gram665_run32_eq : (box27686_7_gram665_run0.bind (run row27686Orientation.signs 24 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a5)) = box27686_7_gram665_run32 := by decide +kernel

private theorem box27686_7_gram665_run : box27686_7_gram663_right.bind (run row27686Orientation.signs 56 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a597a392a390a38793a983a0515031a621a9409840974087a38493a273527321738073637284715371a3414031327084a761a5a67597a375a1a471a37143717031) = box27686_7_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a597a392a390a38793a983a0515031a621a9409840974087a38493a273527321738073637284715371a3414031327084a761a5a67597a375a1a471a37143717031 box27686_7_gram665_run0_eq (box27686_7_gram665_run32_eq)

def box27686_7_gram665 : Tree 12 := .close 56 0x63a996b863b8b39898b696a595629671a651a6218621632161a5987395738273917376a2a62192a0a9409740914061a597a392a390a38793a983a0515031a621a9409840974087a38493a273527321738073637284715371a3414031327084a761a5a67597a375a1a471a37143717031
private theorem box27686_7_gram665_checked : box27686_7_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram665_run (by decide +kernel)

def box27686_7_gram663 : Tree 12 := .split 7 0x98a387a3a051a341a94075a1a471 1 7 (-99572289266461) box27686_7_gram664 box27686_7_gram665
private theorem box27686_7_gram663_checked : box27686_7_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram659_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram663_run box27686_7_gram663_left_eq box27686_7_gram663_right_eq box27686_7_gram664_checked box27686_7_gram665_checked

def box27686_7_gram659 : Tree 12 := .split 2 0x40314371 1 10 (146547105933030) box27686_7_gram660 box27686_7_gram663
private theorem box27686_7_gram659_checked : box27686_7_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram659_run box27686_7_gram659_left_eq box27686_7_gram659_right_eq box27686_7_gram660_checked box27686_7_gram663_checked

private def box27686_7_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram658_right.bind (run row27686Orientation.signs 14 0x9853957385739173974097a387a3a3414031a940a073537143717031))).map Grid.toRows)
private def box27686_7_gram666_run0 : Option (Grid 12) := box27686_7_gram666_run0Rows.map Grid.ofRows
private theorem box27686_7_gram666_run0_eq : (box27686_7_gram658_right.bind (run row27686Orientation.signs 14 0x9853957385739173974097a387a3a3414031a940a073537143717031)) = box27686_7_gram666_run0 := by decide +kernel

private theorem box27686_7_gram666_run : box27686_7_gram658_right.bind (run row27686Orientation.signs 14 0x9853957385739173974097a387a3a3414031a940a073537143717031) = box27686_7_gram666_run0 :=
  box27686_7_gram666_run0_eq

private def box27686_7_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram666_run0 0 0 1 10 (146547105933030) false).map Grid.toRows)
private def box27686_7_gram666_left : Option (Grid 12) := box27686_7_gram666_leftRows.map Grid.ofRows
private theorem box27686_7_gram666_left_eq : splitChild? row27686Orientation.signs box27686_7_gram666_run0 0 0 1 10 (146547105933030) false = box27686_7_gram666_left := by decide +kernel

private def box27686_7_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram666_run0 0 0 1 10 (146547105933030) true).map Grid.toRows)
private def box27686_7_gram666_right : Option (Grid 12) := box27686_7_gram666_rightRows.map Grid.ofRows
private theorem box27686_7_gram666_right_eq : splitChild? row27686Orientation.signs box27686_7_gram666_run0 0 0 1 10 (146547105933030) true = box27686_7_gram666_right := by decide +kernel

private def box27686_7_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram666_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0a490a94087a390a3a9839873a273a073a34132a0a490a94090a38793a983a27398a032a0a940984084a787a380a38493a983a273a0735371a34175a1a471a051))).map Grid.toRows)
private def box27686_7_gram667_run0 : Option (Grid 12) := box27686_7_gram667_run0Rows.map Grid.ofRows
private theorem box27686_7_gram667_run0_eq : (box27686_7_gram666_left.bind (run row27686Orientation.signs 32 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0a490a94087a390a3a9839873a273a073a34132a0a490a94090a38793a983a27398a032a0a940984084a787a380a38493a983a273a0735371a34175a1a471a051)) = box27686_7_gram667_run0 := by decide +kernel

private def box27686_7_gram667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram667_run0.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0))).map Grid.toRows)
private def box27686_7_gram667_run32 : Option (Grid 12) := box27686_7_gram667_run32Rows.map Grid.ofRows
private theorem box27686_7_gram667_run32_eq : (box27686_7_gram667_run0.bind (run row27686Orientation.signs 25 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0)) = box27686_7_gram667_run32 := by decide +kernel

private theorem box27686_7_gram667_run : box27686_7_gram666_left.bind (run row27686Orientation.signs 57 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0a490a94087a390a3a9839873a273a073a34132a0a490a94090a38793a983a27398a032a0a940984084a787a380a38493a983a273a0735371a34175a1a471a051) = box27686_7_gram667_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0a490a94087a390a3a9839873a273a073a34132a0a490a94090a38793a983a27398a032a0a940984084a787a380a38493a983a273a0735371a34175a1a471a051 box27686_7_gram667_run0_eq (box27686_7_gram667_run32_eq)

def box27686_7_gram667 : Tree 12 := .close 57 0x52b6b2a3ba83b573a2735273b792a34192a032a0a490a9409740b3a9b39843a7b79490a3a98397839873a273a073a34132a0a490a94087a390a3a9839873a273a073a34132a0a490a94090a38793a983a27398a032a0a940984084a787a380a38493a983a273a0735371a34175a1a471a051
private theorem box27686_7_gram667_checked : box27686_7_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram667_run (by decide +kernel)

private def box27686_7_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram666_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a27332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341))).map Grid.toRows)
private def box27686_7_gram668_run0 : Option (Grid 12) := box27686_7_gram668_run0Rows.map Grid.ofRows
private theorem box27686_7_gram668_run0_eq : (box27686_7_gram666_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a27332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341)) = box27686_7_gram668_run0 := by decide +kernel

private def box27686_7_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram668_run0.bind (run row27686Orientation.signs 20 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a7))).map Grid.toRows)
private def box27686_7_gram668_run32 : Option (Grid 12) := box27686_7_gram668_run32Rows.map Grid.ofRows
private theorem box27686_7_gram668_run32_eq : (box27686_7_gram668_run0.bind (run row27686Orientation.signs 20 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a7)) = box27686_7_gram668_run32 := by decide +kernel

private theorem box27686_7_gram668_run : box27686_7_gram666_right.bind (run row27686Orientation.signs 52 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a27332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341) = box27686_7_gram668_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a27332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341 box27686_7_gram668_run0_eq (box27686_7_gram668_run32_eq)

private def box27686_7_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram668_run32 0 0 1 7 (-99572289266461) false).map Grid.toRows)
private def box27686_7_gram668_left : Option (Grid 12) := box27686_7_gram668_leftRows.map Grid.ofRows
private theorem box27686_7_gram668_left_eq : splitChild? row27686Orientation.signs box27686_7_gram668_run32 0 0 1 7 (-99572289266461) false = box27686_7_gram668_left := by decide +kernel

private def box27686_7_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_7_gram668_run32 0 0 1 7 (-99572289266461) true).map Grid.toRows)
private def box27686_7_gram668_right : Option (Grid 12) := box27686_7_gram668_rightRows.map Grid.ofRows
private theorem box27686_7_gram668_right_eq : splitChild? row27686Orientation.signs box27686_7_gram668_run32 0 0 1 7 (-99572289266461) true = box27686_7_gram668_right := by decide +kernel

private def box27686_7_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram668_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a3414031a4714371))).map Grid.toRows)
private def box27686_7_gram669_run0 : Option (Grid 12) := box27686_7_gram669_run0Rows.map Grid.ofRows
private theorem box27686_7_gram669_run0_eq : (box27686_7_gram668_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a3414031a4714371)) = box27686_7_gram669_run0 := by decide +kernel

private theorem box27686_7_gram669_run : box27686_7_gram668_left.bind (run row27686Orientation.signs 7 0xa09490a3a983a3414031a4714371) = box27686_7_gram669_run0 :=
  box27686_7_gram669_run0_eq

def box27686_7_gram669 : Tree 12 := .close 7 0xa09490a3a983a3414031a4714371
private theorem box27686_7_gram669_checked : box27686_7_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_7_gram669_run (by decide +kernel)

private def box27686_7_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram668_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a39873a073807396718741a3414031862176219740914086b984a761a597a387a396a390a38493a9838273217391439671a471a371637143718261a6517031a6218621632132a0))).map Grid.toRows)
private def box27686_7_gram670_run0 : Option (Grid 12) := box27686_7_gram670_run0Rows.map Grid.ofRows
private theorem box27686_7_gram670_run0_eq : (box27686_7_gram668_right.bind (run row27686Orientation.signs 32 0x409884a798b687a380a39873a073807396718741a3414031862176219740914086b984a761a597a387a396a390a38493a9838273217391439671a471a371637143718261a6517031a6218621632132a0)) = box27686_7_gram670_run0 := by decide +kernel

private def box27686_7_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_7_gram670_run0.bind (run row27686Orientation.signs 8 0x409884a798b687a380a39873a0738073))).map Grid.toRows)
private def box27686_7_gram670_run32 : Option (Grid 12) := box27686_7_gram670_run32Rows.map Grid.ofRows
private theorem box27686_7_gram670_run32_eq : (box27686_7_gram670_run0.bind (run row27686Orientation.signs 8 0x409884a798b687a380a39873a0738073)) = box27686_7_gram670_run32 := by decide +kernel

private theorem box27686_7_gram670_run : box27686_7_gram668_right.bind (run row27686Orientation.signs 40 0x409884a798b687a380a39873a073807396718741a3414031862176219740914086b984a761a597a387a396a390a38493a9838273217391439671a471a371637143718261a6517031a6218621632132a0) = box27686_7_gram670_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409884a798b687a380a39873a073807396718741a3414031862176219740914086b984a761a597a387a396a390a38493a9838273217391439671a471a371637143718261a6517031a6218621632132a0 box27686_7_gram670_run0_eq (box27686_7_gram670_run32_eq)

def box27686_7_gram670 : Tree 12 := .close 40 0x409884a798b687a380a39873a073807396718741a3414031862176219740914086b984a761a597a387a396a390a38493a9838273217391439671a471a371637143718261a6517031a6218621632132a0
private theorem box27686_7_gram670_checked : box27686_7_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_7_gram670_run (by decide +kernel)

def box27686_7_gram668 : Tree 12 := .split 52 0x61a5a651a62161a5a2738273217376a2a651a62132a061a5a62161a5a2736372a62132a0984084a761a587938493a2732173807332a0984084a787938493a27332a098408493a27332a0a940984084a787a38493a273a0738073a34132a087a3a273a471a051a341 1 7 (-99572289266461) box27686_7_gram669 box27686_7_gram670
private theorem box27686_7_gram668_checked : box27686_7_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram668_run box27686_7_gram668_left_eq box27686_7_gram668_right_eq box27686_7_gram669_checked box27686_7_gram670_checked

def box27686_7_gram666 : Tree 12 := .split 14 0x9853957385739173974097a387a3a3414031a940a073537143717031 1 10 (146547105933030) box27686_7_gram667 box27686_7_gram668
private theorem box27686_7_gram666_checked : box27686_7_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram666_run box27686_7_gram666_left_eq box27686_7_gram666_right_eq box27686_7_gram667_checked box27686_7_gram668_checked

def box27686_7_gram658 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (24322323144044) box27686_7_gram659 box27686_7_gram666
private theorem box27686_7_gram658_checked : box27686_7_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram650_right = true :=
  Tree.checkToFrom_split_eq box27686_7_gram658_run box27686_7_gram658_left_eq box27686_7_gram658_right_eq box27686_7_gram659_checked box27686_7_gram666_checked

def box27686_7_gram650 : Tree 12 := .split 9 0x403192304371a94195414375a47154717031 1 10 (134803401766387) box27686_7_gram651 box27686_7_gram658
theorem box27686_7_gram650_checked : box27686_7_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_7_gram649_left = true :=
  Tree.checkToFrom_split_eq box27686_7_gram650_run box27686_7_gram650_left_eq box27686_7_gram650_right_eq box27686_7_gram651_checked box27686_7_gram658_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
