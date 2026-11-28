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
private def box27686_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram112_left.bind (run row27686Orientation.signs 32 0x9073703173219740713032109073a051703173215021713021303210703173217130213032102130321070317130213032107031713021303210a974a471954170319740713021305471327170417531))).map Grid.toRows)
private def box27686_15_gram113_run0 : Option (Grid 12) := box27686_15_gram113_run0Rows.map Grid.ofRows
private theorem box27686_15_gram113_run0_eq : (box27686_15_gram112_left.bind (run row27686Orientation.signs 32 0x9073703173219740713032109073a051703173215021713021303210703173217130213032102130321070317130213032107031713021303210a974a471954170319740713021305471327170417531)) = box27686_15_gram113_run0 := by decide +kernel

private def box27686_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram113_run0.bind (run row27686Orientation.signs 8 0x9073703173219740713032109073a051))).map Grid.toRows)
private def box27686_15_gram113_run32 : Option (Grid 12) := box27686_15_gram113_run32Rows.map Grid.ofRows
private theorem box27686_15_gram113_run32_eq : (box27686_15_gram113_run0.bind (run row27686Orientation.signs 8 0x9073703173219740713032109073a051)) = box27686_15_gram113_run32 := by decide +kernel

private theorem box27686_15_gram113_run : box27686_15_gram112_left.bind (run row27686Orientation.signs 40 0x9073703173219740713032109073a051703173215021713021303210703173217130213032102130321070317130213032107031713021303210a974a471954170319740713021305471327170417531) = box27686_15_gram113_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x9073703173219740713032109073a051703173215021713021303210703173217130213032102130321070317130213032107031713021303210a974a471954170319740713021305471327170417531 box27686_15_gram113_run0_eq (box27686_15_gram113_run32_eq)

private def box27686_15_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram113_run32 0 0 1 10 (160479671668762) false).map Grid.toRows)
private def box27686_15_gram113_left : Option (Grid 12) := box27686_15_gram113_leftRows.map Grid.ofRows
private theorem box27686_15_gram113_left_eq : splitChild? row27686Orientation.signs box27686_15_gram113_run32 0 0 1 10 (160479671668762) false = box27686_15_gram113_left := by decide +kernel

private def box27686_15_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram113_run32 0 0 1 10 (160479671668762) true).map Grid.toRows)
private def box27686_15_gram113_right : Option (Grid 12) := box27686_15_gram113_rightRows.map Grid.ofRows
private theorem box27686_15_gram113_right_eq : splitChild? row27686Orientation.signs box27686_15_gram113_run32 0 0 1 10 (160479671668762) true = box27686_15_gram113_right := by decide +kernel

private def box27686_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram113_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_15_gram114_run0 : Option (Grid 12) := box27686_15_gram114_run0Rows.map Grid.ofRows
private theorem box27686_15_gram114_run0_eq : (box27686_15_gram113_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_15_gram114_run0 := by decide +kernel

private theorem box27686_15_gram114_run : box27686_15_gram113_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_15_gram114_run0 :=
  box27686_15_gram114_run0_eq

private def box27686_15_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram114_run0 0 0 1 10 (137347822306155) false).map Grid.toRows)
private def box27686_15_gram114_left : Option (Grid 12) := box27686_15_gram114_leftRows.map Grid.ofRows
private theorem box27686_15_gram114_left_eq : splitChild? row27686Orientation.signs box27686_15_gram114_run0 0 0 1 10 (137347822306155) false = box27686_15_gram114_left := by decide +kernel

private def box27686_15_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram114_run0 0 0 1 10 (137347822306155) true).map Grid.toRows)
private def box27686_15_gram114_right : Option (Grid 12) := box27686_15_gram114_rightRows.map Grid.ofRows
private theorem box27686_15_gram114_right_eq : splitChild? row27686Orientation.signs box27686_15_gram114_run0 0 0 1 10 (137347822306155) true = box27686_15_gram114_right := by decide +kernel

private def box27686_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram114_left.bind (run row27686Orientation.signs 4 0xa051504154a1a341))).map Grid.toRows)
private def box27686_15_gram115_run0 : Option (Grid 12) := box27686_15_gram115_run0Rows.map Grid.ofRows
private theorem box27686_15_gram115_run0_eq : (box27686_15_gram114_left.bind (run row27686Orientation.signs 4 0xa051504154a1a341)) = box27686_15_gram115_run0 := by decide +kernel

private theorem box27686_15_gram115_run : box27686_15_gram114_left.bind (run row27686Orientation.signs 4 0xa051504154a1a341) = box27686_15_gram115_run0 :=
  box27686_15_gram115_run0_eq

private def box27686_15_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram115_run0 0 0 3 7 (-9975889395249) false).map Grid.toRows)
private def box27686_15_gram115_left : Option (Grid 12) := box27686_15_gram115_leftRows.map Grid.ofRows
private theorem box27686_15_gram115_left_eq : splitChild? row27686Orientation.signs box27686_15_gram115_run0 0 0 3 7 (-9975889395249) false = box27686_15_gram115_left := by decide +kernel

private def box27686_15_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram115_run0 0 0 3 7 (-9975889395249) true).map Grid.toRows)
private def box27686_15_gram115_right : Option (Grid 12) := box27686_15_gram115_rightRows.map Grid.ofRows
private theorem box27686_15_gram115_right_eq : splitChild? row27686Orientation.signs box27686_15_gram115_run0 0 0 3 7 (-9975889395249) true = box27686_15_gram115_right := by decide +kernel

private def box27686_15_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram115_left.bind (run row27686Orientation.signs 23 0x974080a780a387939073a0417031403198708793a471987043709740713080a39073a0417031713087a3a4717031))).map Grid.toRows)
private def box27686_15_gram116_run0 : Option (Grid 12) := box27686_15_gram116_run0Rows.map Grid.ofRows
private theorem box27686_15_gram116_run0_eq : (box27686_15_gram115_left.bind (run row27686Orientation.signs 23 0x974080a780a387939073a0417031403198708793a471987043709740713080a39073a0417031713087a3a4717031)) = box27686_15_gram116_run0 := by decide +kernel

private theorem box27686_15_gram116_run : box27686_15_gram115_left.bind (run row27686Orientation.signs 23 0x974080a780a387939073a0417031403198708793a471987043709740713080a39073a0417031713087a3a4717031) = box27686_15_gram116_run0 :=
  box27686_15_gram116_run0_eq

private def box27686_15_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram116_run0 0 0 1 7 (-173777039753436) false).map Grid.toRows)
private def box27686_15_gram116_left : Option (Grid 12) := box27686_15_gram116_leftRows.map Grid.ofRows
private theorem box27686_15_gram116_left_eq : splitChild? row27686Orientation.signs box27686_15_gram116_run0 0 0 1 7 (-173777039753436) false = box27686_15_gram116_left := by decide +kernel

private def box27686_15_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram116_run0 0 0 1 7 (-173777039753436) true).map Grid.toRows)
private def box27686_15_gram116_right : Option (Grid 12) := box27686_15_gram116_rightRows.map Grid.ofRows
private theorem box27686_15_gram116_right_eq : splitChild? row27686Orientation.signs box27686_15_gram116_run0 0 0 1 7 (-173777039753436) true = box27686_15_gram116_right := by decide +kernel

private def box27686_15_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram116_left.bind (run row27686Orientation.signs 1 0x7321))).map Grid.toRows)
private def box27686_15_gram117_run0 : Option (Grid 12) := box27686_15_gram117_run0Rows.map Grid.ofRows
private theorem box27686_15_gram117_run0_eq : (box27686_15_gram116_left.bind (run row27686Orientation.signs 1 0x7321)) = box27686_15_gram117_run0 := by decide +kernel

private theorem box27686_15_gram117_run : box27686_15_gram116_left.bind (run row27686Orientation.signs 1 0x7321) = box27686_15_gram117_run0 :=
  box27686_15_gram117_run0_eq

def box27686_15_gram117 : Tree 12 := .close 1 0x7321
private theorem box27686_15_gram117_checked : box27686_15_gram117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram116_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram117_run (by decide +kernel)

private def box27686_15_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram116_right.bind (run row27686Orientation.signs 20 0xa094a983a341a041a4909870974080a787a380a38793a9839073a471a37143717031403198704370))).map Grid.toRows)
private def box27686_15_gram118_run0 : Option (Grid 12) := box27686_15_gram118_run0Rows.map Grid.ofRows
private theorem box27686_15_gram118_run0_eq : (box27686_15_gram116_right.bind (run row27686Orientation.signs 20 0xa094a983a341a041a4909870974080a787a380a38793a9839073a471a37143717031403198704370)) = box27686_15_gram118_run0 := by decide +kernel

private theorem box27686_15_gram118_run : box27686_15_gram116_right.bind (run row27686Orientation.signs 20 0xa094a983a341a041a4909870974080a787a380a38793a9839073a471a37143717031403198704370) = box27686_15_gram118_run0 :=
  box27686_15_gram118_run0_eq

def box27686_15_gram118 : Tree 12 := .close 20 0xa094a983a341a041a4909870974080a787a380a38793a9839073a471a37143717031403198704370
private theorem box27686_15_gram118_checked : box27686_15_gram118.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram116_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram118_run (by decide +kernel)

def box27686_15_gram116 : Tree 12 := .split 23 0x974080a780a387939073a0417031403198708793a471987043709740713080a39073a0417031713087a3a4717031 1 7 (-173777039753436) box27686_15_gram117 box27686_15_gram118
private theorem box27686_15_gram116_checked : box27686_15_gram116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram115_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram116_run box27686_15_gram116_left_eq box27686_15_gram116_right_eq box27686_15_gram117_checked box27686_15_gram118_checked

private def box27686_15_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram115_right.bind (run row27686Orientation.signs 12 0xa983a9709870a370974087a380a3a07390737031a3707130))).map Grid.toRows)
private def box27686_15_gram119_run0 : Option (Grid 12) := box27686_15_gram119_run0Rows.map Grid.ofRows
private theorem box27686_15_gram119_run0_eq : (box27686_15_gram115_right.bind (run row27686Orientation.signs 12 0xa983a9709870a370974087a380a3a07390737031a3707130)) = box27686_15_gram119_run0 := by decide +kernel

private theorem box27686_15_gram119_run : box27686_15_gram115_right.bind (run row27686Orientation.signs 12 0xa983a9709870a370974087a380a3a07390737031a3707130) = box27686_15_gram119_run0 :=
  box27686_15_gram119_run0_eq

def box27686_15_gram119 : Tree 12 := .close 12 0xa983a9709870a370974087a380a3a07390737031a3707130
private theorem box27686_15_gram119_checked : box27686_15_gram119.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram115_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram119_run (by decide +kernel)

def box27686_15_gram115 : Tree 12 := .split 4 0xa051504154a1a341 3 7 (-9975889395249) box27686_15_gram116 box27686_15_gram119
private theorem box27686_15_gram115_checked : box27686_15_gram115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram114_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram115_run box27686_15_gram115_left_eq box27686_15_gram115_right_eq box27686_15_gram116_checked box27686_15_gram119_checked

private def box27686_15_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram114_right.bind (run row27686Orientation.signs 5 0x87a380a375a1a341a041))).map Grid.toRows)
private def box27686_15_gram120_run0 : Option (Grid 12) := box27686_15_gram120_run0Rows.map Grid.ofRows
private theorem box27686_15_gram120_run0_eq : (box27686_15_gram114_right.bind (run row27686Orientation.signs 5 0x87a380a375a1a341a041)) = box27686_15_gram120_run0 := by decide +kernel

private theorem box27686_15_gram120_run : box27686_15_gram114_right.bind (run row27686Orientation.signs 5 0x87a380a375a1a341a041) = box27686_15_gram120_run0 :=
  box27686_15_gram120_run0_eq

private def box27686_15_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram120_run0 0 0 3 7 (-9975889395249) false).map Grid.toRows)
private def box27686_15_gram120_left : Option (Grid 12) := box27686_15_gram120_leftRows.map Grid.ofRows
private theorem box27686_15_gram120_left_eq : splitChild? row27686Orientation.signs box27686_15_gram120_run0 0 0 3 7 (-9975889395249) false = box27686_15_gram120_left := by decide +kernel

private def box27686_15_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram120_run0 0 0 3 7 (-9975889395249) true).map Grid.toRows)
private def box27686_15_gram120_right : Option (Grid 12) := box27686_15_gram120_rightRows.map Grid.ofRows
private theorem box27686_15_gram120_right_eq : splitChild? row27686Orientation.signs box27686_15_gram120_run0 0 0 3 7 (-9975889395249) true = box27686_15_gram120_right := by decide +kernel

private theorem box27686_15_gram121_run : box27686_15_gram120_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram120_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram120_left

private def box27686_15_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram120_left 0 0 1 7 (-173777039753436) false).map Grid.toRows)
private def box27686_15_gram121_left : Option (Grid 12) := box27686_15_gram121_leftRows.map Grid.ofRows
private theorem box27686_15_gram121_left_eq : splitChild? row27686Orientation.signs box27686_15_gram120_left 0 0 1 7 (-173777039753436) false = box27686_15_gram121_left := by decide +kernel

private def box27686_15_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram120_left 0 0 1 7 (-173777039753436) true).map Grid.toRows)
private def box27686_15_gram121_right : Option (Grid 12) := box27686_15_gram121_rightRows.map Grid.ofRows
private theorem box27686_15_gram121_right_eq : splitChild? row27686Orientation.signs box27686_15_gram120_left 0 0 1 7 (-173777039753436) true = box27686_15_gram121_right := by decide +kernel

private def box27686_15_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram121_left.bind (run row27686Orientation.signs 1 0x7321))).map Grid.toRows)
private def box27686_15_gram122_run0 : Option (Grid 12) := box27686_15_gram122_run0Rows.map Grid.ofRows
private theorem box27686_15_gram122_run0_eq : (box27686_15_gram121_left.bind (run row27686Orientation.signs 1 0x7321)) = box27686_15_gram122_run0 := by decide +kernel

private theorem box27686_15_gram122_run : box27686_15_gram121_left.bind (run row27686Orientation.signs 1 0x7321) = box27686_15_gram122_run0 :=
  box27686_15_gram122_run0_eq

def box27686_15_gram122 : Tree 12 := .close 1 0x7321
private theorem box27686_15_gram122_checked : box27686_15_gram122.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram121_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram122_run (by decide +kernel)

private def box27686_15_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram121_right.bind (run row27686Orientation.signs 6 0x87939870974087a350737031))).map Grid.toRows)
private def box27686_15_gram123_run0 : Option (Grid 12) := box27686_15_gram123_run0Rows.map Grid.ofRows
private theorem box27686_15_gram123_run0_eq : (box27686_15_gram121_right.bind (run row27686Orientation.signs 6 0x87939870974087a350737031)) = box27686_15_gram123_run0 := by decide +kernel

private theorem box27686_15_gram123_run : box27686_15_gram121_right.bind (run row27686Orientation.signs 6 0x87939870974087a350737031) = box27686_15_gram123_run0 :=
  box27686_15_gram123_run0_eq

private def box27686_15_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram123_run0 0 0 1 10 (148913746987458) false).map Grid.toRows)
private def box27686_15_gram123_left : Option (Grid 12) := box27686_15_gram123_leftRows.map Grid.ofRows
private theorem box27686_15_gram123_left_eq : splitChild? row27686Orientation.signs box27686_15_gram123_run0 0 0 1 10 (148913746987458) false = box27686_15_gram123_left := by decide +kernel

private def box27686_15_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram123_run0 0 0 1 10 (148913746987458) true).map Grid.toRows)
private def box27686_15_gram123_right : Option (Grid 12) := box27686_15_gram123_rightRows.map Grid.ofRows
private theorem box27686_15_gram123_right_eq : splitChild? row27686Orientation.signs box27686_15_gram123_run0 0 0 1 10 (148913746987458) true = box27686_15_gram123_right := by decide +kernel

private def box27686_15_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram123_left.bind (run row27686Orientation.signs 3 0x73a8a370a051))).map Grid.toRows)
private def box27686_15_gram124_run0 : Option (Grid 12) := box27686_15_gram124_run0Rows.map Grid.ofRows
private theorem box27686_15_gram124_run0_eq : (box27686_15_gram123_left.bind (run row27686Orientation.signs 3 0x73a8a370a051)) = box27686_15_gram124_run0 := by decide +kernel

private theorem box27686_15_gram124_run : box27686_15_gram123_left.bind (run row27686Orientation.signs 3 0x73a8a370a051) = box27686_15_gram124_run0 :=
  box27686_15_gram124_run0_eq

def box27686_15_gram124 : Tree 12 := .close 3 0x73a8a370a051
private theorem box27686_15_gram124_checked : box27686_15_gram124.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram123_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram124_run (by decide +kernel)

private def box27686_15_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram123_right.bind (run row27686Orientation.signs 11 0xa083a073a3517031a37073a880a7a375537175a1a051))).map Grid.toRows)
private def box27686_15_gram125_run0 : Option (Grid 12) := box27686_15_gram125_run0Rows.map Grid.ofRows
private theorem box27686_15_gram125_run0_eq : (box27686_15_gram123_right.bind (run row27686Orientation.signs 11 0xa083a073a3517031a37073a880a7a375537175a1a051)) = box27686_15_gram125_run0 := by decide +kernel

private theorem box27686_15_gram125_run : box27686_15_gram123_right.bind (run row27686Orientation.signs 11 0xa083a073a3517031a37073a880a7a375537175a1a051) = box27686_15_gram125_run0 :=
  box27686_15_gram125_run0_eq

def box27686_15_gram125 : Tree 12 := .close 11 0xa083a073a3517031a37073a880a7a375537175a1a051
private theorem box27686_15_gram125_checked : box27686_15_gram125.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram123_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram125_run (by decide +kernel)

def box27686_15_gram123 : Tree 12 := .split 6 0x87939870974087a350737031 1 10 (148913746987458) box27686_15_gram124 box27686_15_gram125
private theorem box27686_15_gram123_checked : box27686_15_gram123.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram121_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram123_run box27686_15_gram123_left_eq box27686_15_gram123_right_eq box27686_15_gram124_checked box27686_15_gram125_checked

def box27686_15_gram121 : Tree 12 := .split 0 0x0 1 7 (-173777039753436) box27686_15_gram122 box27686_15_gram123
private theorem box27686_15_gram121_checked : box27686_15_gram121.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram120_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram121_run box27686_15_gram121_left_eq box27686_15_gram121_right_eq box27686_15_gram122_checked box27686_15_gram123_checked

private def box27686_15_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram120_right.bind (run row27686Orientation.signs 9 0x73a8a375879375a153717531732198707130))).map Grid.toRows)
private def box27686_15_gram126_run0 : Option (Grid 12) := box27686_15_gram126_run0Rows.map Grid.ofRows
private theorem box27686_15_gram126_run0_eq : (box27686_15_gram120_right.bind (run row27686Orientation.signs 9 0x73a8a375879375a153717531732198707130)) = box27686_15_gram126_run0 := by decide +kernel

private theorem box27686_15_gram126_run : box27686_15_gram120_right.bind (run row27686Orientation.signs 9 0x73a8a375879375a153717531732198707130) = box27686_15_gram126_run0 :=
  box27686_15_gram126_run0_eq

def box27686_15_gram126 : Tree 12 := .close 9 0x73a8a375879375a153717531732198707130
private theorem box27686_15_gram126_checked : box27686_15_gram126.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram120_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram126_run (by decide +kernel)

def box27686_15_gram120 : Tree 12 := .split 5 0x87a380a375a1a341a041 3 7 (-9975889395249) box27686_15_gram121 box27686_15_gram126
private theorem box27686_15_gram120_checked : box27686_15_gram120.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram120_run box27686_15_gram120_left_eq box27686_15_gram120_right_eq box27686_15_gram121_checked box27686_15_gram126_checked

def box27686_15_gram114 : Tree 12 := .split 1 0xa471 1 10 (137347822306155) box27686_15_gram115 box27686_15_gram120
private theorem box27686_15_gram114_checked : box27686_15_gram114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram113_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram114_run box27686_15_gram114_left_eq box27686_15_gram114_right_eq box27686_15_gram115_checked box27686_15_gram120_checked

private def box27686_15_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram113_right.bind (run row27686Orientation.signs 32 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b39861a5a6754375a17587a375a3879398735371a35170314031987097407130437587a380a3a07390735471537173514031437575a354a1a471a451a351a9709740))).map Grid.toRows)
private def box27686_15_gram127_run0 : Option (Grid 12) := box27686_15_gram127_run0Rows.map Grid.ofRows
private theorem box27686_15_gram127_run0_eq : (box27686_15_gram113_right.bind (run row27686Orientation.signs 32 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b39861a5a6754375a17587a375a3879398735371a35170314031987097407130437587a380a3a07390735471537173514031437575a354a1a471a451a351a9709740)) = box27686_15_gram127_run0 := by decide +kernel

private def box27686_15_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram127_run0.bind (run row27686Orientation.signs 32 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b398))).map Grid.toRows)
private def box27686_15_gram127_run32 : Option (Grid 12) := box27686_15_gram127_run32Rows.map Grid.ofRows
private theorem box27686_15_gram127_run32_eq : (box27686_15_gram127_run0.bind (run row27686Orientation.signs 32 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b398)) = box27686_15_gram127_run32 := by decide +kernel

private def box27686_15_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram127_run32.bind (run row27686Orientation.signs 32 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a351735170314031))).map Grid.toRows)
private def box27686_15_gram127_run64 : Option (Grid 12) := box27686_15_gram127_run64Rows.map Grid.ofRows
private theorem box27686_15_gram127_run64_eq : (box27686_15_gram127_run32.bind (run row27686Orientation.signs 32 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a351735170314031)) = box27686_15_gram127_run64 := by decide +kernel

private def box27686_15_gram127_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram127_run64.bind (run row27686Orientation.signs 11 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81))).map Grid.toRows)
private def box27686_15_gram127_run96 : Option (Grid 12) := box27686_15_gram127_run96Rows.map Grid.ofRows
private theorem box27686_15_gram127_run96_eq : (box27686_15_gram127_run64.bind (run row27686Orientation.signs 11 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81)) = box27686_15_gram127_run96 := by decide +kernel

private theorem box27686_15_gram127_run : box27686_15_gram113_right.bind (run row27686Orientation.signs 107 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b39861a5a6754375a17587a375a3879398735371a35170314031987097407130437587a380a3a07390735471537173514031437575a354a1a471a451a351a9709740) = box27686_15_gram127_run96 :=
  run_from_eq row27686Orientation.signs 32 75 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b39861a5a6754375a17587a375a3879398735371a35170314031987097407130437587a380a3a07390735471537173514031437575a354a1a471a451a351a9709740 box27686_15_gram127_run0_eq (run_from_eq row27686Orientation.signs 32 43 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b398 box27686_15_gram127_run32_eq (run_from_eq row27686Orientation.signs 32 11 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a351735170314031 box27686_15_gram127_run64_eq (box27686_15_gram127_run96_eq)))

def box27686_15_gram127 : Tree 12 := .close 107 0x73b5b795b7a375a3ba93b793a983a973b5739853ba81b781a35173519740713085b9b3a9b7a8b198539795b691a5b375a17587a375a38793b193ba83a983b783a97398739673b573957376535371a3517351703140316321974071306320b3a995b8b7a8b39885a791a561a5a6754375a17587a375a38793a983b783a9739873957385735371a351735170314031602197407130b39861a5a6754375a17587a375a3879398735371a35170314031987097407130437587a380a3a07390735471537173514031437575a354a1a471a451a351a9709740
private theorem box27686_15_gram127_checked : box27686_15_gram127.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram113_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram127_run (by decide +kernel)

def box27686_15_gram113 : Tree 12 := .split 40 0x9073703173219740713032109073a051703173215021713021303210703173217130213032102130321070317130213032107031713021303210a974a471954170319740713021305471327170417531 1 10 (160479671668762) box27686_15_gram114 box27686_15_gram127
theorem box27686_15_gram113_checked : box27686_15_gram113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram112_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram113_run box27686_15_gram113_left_eq box27686_15_gram113_right_eq box27686_15_gram114_checked box27686_15_gram127_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
