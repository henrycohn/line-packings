module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram650_run : box27686_20_gram614_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram614_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram614_right

private def box27686_20_gram650_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram614_right 0 0 3 7 (65107119712877) false).map Grid.toRows)
private def box27686_20_gram650_left : Option (Grid 12) := box27686_20_gram650_leftRows.map Grid.ofRows
private theorem box27686_20_gram650_left_eq : splitChild? row27686Orientation.signs box27686_20_gram614_right 0 0 3 7 (65107119712877) false = box27686_20_gram650_left := by decide +kernel

private def box27686_20_gram650_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram614_right 0 0 3 7 (65107119712877) true).map Grid.toRows)
private def box27686_20_gram650_right : Option (Grid 12) := box27686_20_gram650_rightRows.map Grid.ofRows
private theorem box27686_20_gram650_right_eq : splitChild? row27686Orientation.signs box27686_20_gram614_right 0 0 3 7 (65107119712877) true = box27686_20_gram650_right := by decide +kernel

private theorem box27686_20_gram651_run : box27686_20_gram650_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram650_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram650_left

private def box27686_20_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram650_left 0 0 1 10 (161851649837042) false).map Grid.toRows)
private def box27686_20_gram651_left : Option (Grid 12) := box27686_20_gram651_leftRows.map Grid.ofRows
private theorem box27686_20_gram651_left_eq : splitChild? row27686Orientation.signs box27686_20_gram650_left 0 0 1 10 (161851649837042) false = box27686_20_gram651_left := by decide +kernel

private def box27686_20_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram650_left 0 0 1 10 (161851649837042) true).map Grid.toRows)
private def box27686_20_gram651_right : Option (Grid 12) := box27686_20_gram651_rightRows.map Grid.ofRows
private theorem box27686_20_gram651_right_eq : splitChild? row27686Orientation.signs box27686_20_gram650_left 0 0 1 10 (161851649837042) true = box27686_20_gram651_right := by decide +kernel

private theorem box27686_20_gram652_run : box27686_20_gram651_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram651_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram651_left

private def box27686_20_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram651_left 0 0 1 7 (-151419485773518) false).map Grid.toRows)
private def box27686_20_gram652_left : Option (Grid 12) := box27686_20_gram652_leftRows.map Grid.ofRows
private theorem box27686_20_gram652_left_eq : splitChild? row27686Orientation.signs box27686_20_gram651_left 0 0 1 7 (-151419485773518) false = box27686_20_gram652_left := by decide +kernel

private def box27686_20_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram651_left 0 0 1 7 (-151419485773518) true).map Grid.toRows)
private def box27686_20_gram652_right : Option (Grid 12) := box27686_20_gram652_rightRows.map Grid.ofRows
private theorem box27686_20_gram652_right_eq : splitChild? row27686Orientation.signs box27686_20_gram651_left 0 0 1 7 (-151419485773518) true = box27686_20_gram652_right := by decide +kernel

private def box27686_20_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram652_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_20_gram653_run0 : Option (Grid 12) := box27686_20_gram653_run0Rows.map Grid.ofRows
private theorem box27686_20_gram653_run0_eq : (box27686_20_gram652_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_20_gram653_run0 := by decide +kernel

private theorem box27686_20_gram653_run : box27686_20_gram652_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_20_gram653_run0 :=
  box27686_20_gram653_run0_eq

def box27686_20_gram653 : Tree 12 := .close 3 0x321021733271
private theorem box27686_20_gram653_checked : box27686_20_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram652_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram653_run (by decide +kernel)

private def box27686_20_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram652_right.bind (run row27686Orientation.signs 4 0xa97475a1a4719741))).map Grid.toRows)
private def box27686_20_gram654_run0 : Option (Grid 12) := box27686_20_gram654_run0Rows.map Grid.ofRows
private theorem box27686_20_gram654_run0_eq : (box27686_20_gram652_right.bind (run row27686Orientation.signs 4 0xa97475a1a4719741)) = box27686_20_gram654_run0 := by decide +kernel

private theorem box27686_20_gram654_run : box27686_20_gram652_right.bind (run row27686Orientation.signs 4 0xa97475a1a4719741) = box27686_20_gram654_run0 :=
  box27686_20_gram654_run0_eq

private def box27686_20_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram654_run0 0 0 3 7 (41347146304805) false).map Grid.toRows)
private def box27686_20_gram654_left : Option (Grid 12) := box27686_20_gram654_leftRows.map Grid.ofRows
private theorem box27686_20_gram654_left_eq : splitChild? row27686Orientation.signs box27686_20_gram654_run0 0 0 3 7 (41347146304805) false = box27686_20_gram654_left := by decide +kernel

private def box27686_20_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram654_run0 0 0 3 7 (41347146304805) true).map Grid.toRows)
private def box27686_20_gram654_right : Option (Grid 12) := box27686_20_gram654_rightRows.map Grid.ofRows
private theorem box27686_20_gram654_right_eq : splitChild? row27686Orientation.signs box27686_20_gram654_run0 0 0 3 7 (41347146304805) true = box27686_20_gram654_right := by decide +kernel

private def box27686_20_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram654_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram655_run0 : Option (Grid 12) := box27686_20_gram655_run0Rows.map Grid.ofRows
private theorem box27686_20_gram655_run0_eq : (box27686_20_gram654_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram655_run0 := by decide +kernel

private theorem box27686_20_gram655_run : box27686_20_gram654_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram655_run0 :=
  box27686_20_gram655_run0_eq

private def box27686_20_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram655_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram655_left : Option (Grid 12) := box27686_20_gram655_leftRows.map Grid.ofRows
private theorem box27686_20_gram655_left_eq : splitChild? row27686Orientation.signs box27686_20_gram655_run0 0 0 1 10 (138943994674910) false = box27686_20_gram655_left := by decide +kernel

private def box27686_20_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram655_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram655_right : Option (Grid 12) := box27686_20_gram655_rightRows.map Grid.ofRows
private theorem box27686_20_gram655_right_eq : splitChild? row27686Orientation.signs box27686_20_gram655_run0 0 0 1 10 (138943994674910) true = box27686_20_gram655_right := by decide +kernel

private def box27686_20_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram655_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1))).map Grid.toRows)
private def box27686_20_gram656_run0 : Option (Grid 12) := box27686_20_gram656_run0Rows.map Grid.ofRows
private theorem box27686_20_gram656_run0_eq : (box27686_20_gram655_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1)) = box27686_20_gram656_run0 := by decide +kernel

private theorem box27686_20_gram656_run : box27686_20_gram655_left.bind (run row27686Orientation.signs 5 0x4351a051507375a154a1) = box27686_20_gram656_run0 :=
  box27686_20_gram656_run0_eq

private def box27686_20_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram656_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram656_left : Option (Grid 12) := box27686_20_gram656_leftRows.map Grid.ofRows
private theorem box27686_20_gram656_left_eq : splitChild? row27686Orientation.signs box27686_20_gram656_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram656_left := by decide +kernel

private def box27686_20_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram656_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram656_right : Option (Grid 12) := box27686_20_gram656_rightRows.map Grid.ofRows
private theorem box27686_20_gram656_right_eq : splitChild? row27686Orientation.signs box27686_20_gram656_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram656_right := by decide +kernel

private def box27686_20_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram656_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a47154715371437175317031))).map Grid.toRows)
private def box27686_20_gram657_run0 : Option (Grid 12) := box27686_20_gram657_run0Rows.map Grid.ofRows
private theorem box27686_20_gram657_run0_eq : (box27686_20_gram656_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a47154715371437175317031)) = box27686_20_gram657_run0 := by decide +kernel

private theorem box27686_20_gram657_run : box27686_20_gram656_left.bind (run row27686Orientation.signs 29 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a47154715371437175317031) = box27686_20_gram657_run0 :=
  box27686_20_gram657_run0_eq

def box27686_20_gram657 : Tree 12 := .close 29 0xa983a34198a0a490a940a983907380734351403198709740a37587a380a3a073547153714351a3414031a37575a1a47154715371437175317031
private theorem box27686_20_gram657_checked : box27686_20_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram656_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram657_run (by decide +kernel)

private def box27686_20_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram656_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371))).map Grid.toRows)
private def box27686_20_gram658_run0 : Option (Grid 12) := box27686_20_gram658_run0Rows.map Grid.ofRows
private theorem box27686_20_gram658_run0_eq : (box27686_20_gram656_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371)) = box27686_20_gram658_run0 := by decide +kernel

private theorem box27686_20_gram658_run : box27686_20_gram656_right.bind (run row27686Orientation.signs 5 0x87a3a3414031a4714371) = box27686_20_gram658_run0 :=
  box27686_20_gram658_run0_eq

private def box27686_20_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram658_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram658_left : Option (Grid 12) := box27686_20_gram658_leftRows.map Grid.ofRows
private theorem box27686_20_gram658_left_eq : splitChild? row27686Orientation.signs box27686_20_gram658_run0 0 0 3 7 (29467159600769) false = box27686_20_gram658_left := by decide +kernel

private def box27686_20_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram658_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram658_right : Option (Grid 12) := box27686_20_gram658_rightRows.map Grid.ofRows
private theorem box27686_20_gram658_right_eq : splitChild? row27686Orientation.signs box27686_20_gram658_run0 0 0 3 7 (29467159600769) true = box27686_20_gram658_right := by decide +kernel

private def box27686_20_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram658_left.bind (run row27686Orientation.signs 22 0xa094a983a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031))).map Grid.toRows)
private def box27686_20_gram659_run0 : Option (Grid 12) := box27686_20_gram659_run0Rows.map Grid.ofRows
private theorem box27686_20_gram659_run0_eq : (box27686_20_gram658_left.bind (run row27686Orientation.signs 22 0xa094a983a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031)) = box27686_20_gram659_run0 := by decide +kernel

private theorem box27686_20_gram659_run : box27686_20_gram658_left.bind (run row27686Orientation.signs 22 0xa094a983a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031) = box27686_20_gram659_run0 :=
  box27686_20_gram659_run0_eq

def box27686_20_gram659 : Tree 12 := .close 22 0xa094a983a34198a0a490a940984084a787938493a983a07390738073a34140319870974087a3807343717031
private theorem box27686_20_gram659_checked : box27686_20_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram658_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram659_run (by decide +kernel)

private def box27686_20_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram658_right.bind (run row27686Orientation.signs 16 0xa094a983a34198a0a490a940a983a0739073a341403198709740807343717031))).map Grid.toRows)
private def box27686_20_gram660_run0 : Option (Grid 12) := box27686_20_gram660_run0Rows.map Grid.ofRows
private theorem box27686_20_gram660_run0_eq : (box27686_20_gram658_right.bind (run row27686Orientation.signs 16 0xa094a983a34198a0a490a940a983a0739073a341403198709740807343717031)) = box27686_20_gram660_run0 := by decide +kernel

private theorem box27686_20_gram660_run : box27686_20_gram658_right.bind (run row27686Orientation.signs 16 0xa094a983a34198a0a490a940a983a0739073a341403198709740807343717031) = box27686_20_gram660_run0 :=
  box27686_20_gram660_run0_eq

def box27686_20_gram660 : Tree 12 := .close 16 0xa094a983a34198a0a490a940a983a0739073a341403198709740807343717031
private theorem box27686_20_gram660_checked : box27686_20_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram658_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram660_run (by decide +kernel)

def box27686_20_gram658 : Tree 12 := .split 5 0x87a3a3414031a4714371 3 7 (29467159600769) box27686_20_gram659 box27686_20_gram660
private theorem box27686_20_gram658_checked : box27686_20_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram656_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram658_run box27686_20_gram658_left_eq box27686_20_gram658_right_eq box27686_20_gram659_checked box27686_20_gram660_checked

def box27686_20_gram656 : Tree 12 := .split 5 0x4351a051507375a154a1 1 7 (-133727912643149) box27686_20_gram657 box27686_20_gram658
private theorem box27686_20_gram656_checked : box27686_20_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram656_run box27686_20_gram656_left_eq box27686_20_gram656_right_eq box27686_20_gram657_checked box27686_20_gram658_checked

private def box27686_20_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram655_right.bind (run row27686Orientation.signs 2 0x43515471))).map Grid.toRows)
private def box27686_20_gram661_run0 : Option (Grid 12) := box27686_20_gram661_run0Rows.map Grid.ofRows
private theorem box27686_20_gram661_run0_eq : (box27686_20_gram655_right.bind (run row27686Orientation.signs 2 0x43515471)) = box27686_20_gram661_run0 := by decide +kernel

private theorem box27686_20_gram661_run : box27686_20_gram655_right.bind (run row27686Orientation.signs 2 0x43515471) = box27686_20_gram661_run0 :=
  box27686_20_gram661_run0_eq

private def box27686_20_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram661_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram661_left : Option (Grid 12) := box27686_20_gram661_leftRows.map Grid.ofRows
private theorem box27686_20_gram661_left_eq : splitChild? row27686Orientation.signs box27686_20_gram661_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram661_left := by decide +kernel

private def box27686_20_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram661_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram661_right : Option (Grid 12) := box27686_20_gram661_rightRows.map Grid.ofRows
private theorem box27686_20_gram661_right_eq : splitChild? row27686Orientation.signs box27686_20_gram661_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram661_right := by decide +kernel

private def box27686_20_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram661_left.bind (run row27686Orientation.signs 4 0x753171a575a17531))).map Grid.toRows)
private def box27686_20_gram662_run0 : Option (Grid 12) := box27686_20_gram662_run0Rows.map Grid.ofRows
private theorem box27686_20_gram662_run0_eq : (box27686_20_gram661_left.bind (run row27686Orientation.signs 4 0x753171a575a17531)) = box27686_20_gram662_run0 := by decide +kernel

private theorem box27686_20_gram662_run : box27686_20_gram661_left.bind (run row27686Orientation.signs 4 0x753171a575a17531) = box27686_20_gram662_run0 :=
  box27686_20_gram662_run0_eq

def box27686_20_gram662 : Tree 12 := .close 4 0x753171a575a17531
private theorem box27686_20_gram662_checked : box27686_20_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram661_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram662_run (by decide +kernel)

private def box27686_20_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram661_right.bind (run row27686Orientation.signs 26 0x84a7879398408493984084a7849398a3a9409740907370515031974087a380a3a07353717051a3414031507375a1a47143717031))).map Grid.toRows)
private def box27686_20_gram663_run0 : Option (Grid 12) := box27686_20_gram663_run0Rows.map Grid.ofRows
private theorem box27686_20_gram663_run0_eq : (box27686_20_gram661_right.bind (run row27686Orientation.signs 26 0x84a7879398408493984084a7849398a3a9409740907370515031974087a380a3a07353717051a3414031507375a1a47143717031)) = box27686_20_gram663_run0 := by decide +kernel

private theorem box27686_20_gram663_run : box27686_20_gram661_right.bind (run row27686Orientation.signs 26 0x84a7879398408493984084a7849398a3a9409740907370515031974087a380a3a07353717051a3414031507375a1a47143717031) = box27686_20_gram663_run0 :=
  box27686_20_gram663_run0_eq

private def box27686_20_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram663_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram663_left : Option (Grid 12) := box27686_20_gram663_leftRows.map Grid.ofRows
private theorem box27686_20_gram663_left_eq : splitChild? row27686Orientation.signs box27686_20_gram663_run0 0 0 3 7 (29467159600769) false = box27686_20_gram663_left := by decide +kernel

private def box27686_20_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram663_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram663_right : Option (Grid 12) := box27686_20_gram663_rightRows.map Grid.ofRows
private theorem box27686_20_gram663_right_eq : splitChild? row27686Orientation.signs box27686_20_gram663_run0 0 0 3 7 (29467159600769) true = box27686_20_gram663_right := by decide +kernel

private def box27686_20_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram663_left.bind (run row27686Orientation.signs 14 0x98738793907340319840974084a787a3879384938073437170319840))).map Grid.toRows)
private def box27686_20_gram664_run0 : Option (Grid 12) := box27686_20_gram664_run0Rows.map Grid.ofRows
private theorem box27686_20_gram664_run0_eq : (box27686_20_gram663_left.bind (run row27686Orientation.signs 14 0x98738793907340319840974084a787a3879384938073437170319840)) = box27686_20_gram664_run0 := by decide +kernel

private theorem box27686_20_gram664_run : box27686_20_gram663_left.bind (run row27686Orientation.signs 14 0x98738793907340319840974084a787a3879384938073437170319840) = box27686_20_gram664_run0 :=
  box27686_20_gram664_run0_eq

private def box27686_20_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram664_run0 0 0 1 10 (150397822255976) false).map Grid.toRows)
private def box27686_20_gram664_left : Option (Grid 12) := box27686_20_gram664_leftRows.map Grid.ofRows
private theorem box27686_20_gram664_left_eq : splitChild? row27686Orientation.signs box27686_20_gram664_run0 0 0 1 10 (150397822255976) false = box27686_20_gram664_left := by decide +kernel

private def box27686_20_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram664_run0 0 0 1 10 (150397822255976) true).map Grid.toRows)
private def box27686_20_gram664_right : Option (Grid 12) := box27686_20_gram664_rightRows.map Grid.ofRows
private theorem box27686_20_gram664_right_eq : splitChild? row27686Orientation.signs box27686_20_gram664_run0 0 0 1 10 (150397822255976) true = box27686_20_gram664_right := by decide +kernel

private def box27686_20_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram664_left.bind (run row27686Orientation.signs 17 0x10a991a791a490a4a094917497a390a3a983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_20_gram665_run0 : Option (Grid 12) := box27686_20_gram665_run0Rows.map Grid.ofRows
private theorem box27686_20_gram665_run0_eq : (box27686_20_gram664_left.bind (run row27686Orientation.signs 17 0x10a991a791a490a4a094917497a390a3a983a341a490a940a983a073a471a051a341)) = box27686_20_gram665_run0 := by decide +kernel

private theorem box27686_20_gram665_run : box27686_20_gram664_left.bind (run row27686Orientation.signs 17 0x10a991a791a490a4a094917497a390a3a983a341a490a940a983a073a471a051a341) = box27686_20_gram665_run0 :=
  box27686_20_gram665_run0_eq

def box27686_20_gram665 : Tree 12 := .close 17 0x10a991a791a490a4a094917497a390a3a983a341a490a940a983a073a471a051a341
private theorem box27686_20_gram665_checked : box27686_20_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram665_run (by decide +kernel)

private def box27686_20_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram664_right.bind (run row27686Orientation.signs 3 0xa273a051a341))).map Grid.toRows)
private def box27686_20_gram666_run0 : Option (Grid 12) := box27686_20_gram666_run0Rows.map Grid.ofRows
private theorem box27686_20_gram666_run0_eq : (box27686_20_gram664_right.bind (run row27686Orientation.signs 3 0xa273a051a341)) = box27686_20_gram666_run0 := by decide +kernel

private theorem box27686_20_gram666_run : box27686_20_gram664_right.bind (run row27686Orientation.signs 3 0xa273a051a341) = box27686_20_gram666_run0 :=
  box27686_20_gram666_run0_eq

private def box27686_20_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram666_run0 0 0 1 7 (-124882126077964) false).map Grid.toRows)
private def box27686_20_gram666_left : Option (Grid 12) := box27686_20_gram666_leftRows.map Grid.ofRows
private theorem box27686_20_gram666_left_eq : splitChild? row27686Orientation.signs box27686_20_gram666_run0 0 0 1 7 (-124882126077964) false = box27686_20_gram666_left := by decide +kernel

private def box27686_20_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram666_run0 0 0 1 7 (-124882126077964) true).map Grid.toRows)
private def box27686_20_gram666_right : Option (Grid 12) := box27686_20_gram666_rightRows.map Grid.ofRows
private theorem box27686_20_gram666_right_eq : splitChild? row27686Orientation.signs box27686_20_gram666_run0 0 0 1 7 (-124882126077964) true = box27686_20_gram666_right := by decide +kernel

private def box27686_20_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram666_left.bind (run row27686Orientation.signs 5 0x73a8a37575a387937531))).map Grid.toRows)
private def box27686_20_gram667_run0 : Option (Grid 12) := box27686_20_gram667_run0Rows.map Grid.ofRows
private theorem box27686_20_gram667_run0_eq : (box27686_20_gram666_left.bind (run row27686Orientation.signs 5 0x73a8a37575a387937531)) = box27686_20_gram667_run0 := by decide +kernel

private theorem box27686_20_gram667_run : box27686_20_gram666_left.bind (run row27686Orientation.signs 5 0x73a8a37575a387937531) = box27686_20_gram667_run0 :=
  box27686_20_gram667_run0_eq

def box27686_20_gram667 : Tree 12 := .close 5 0x73a8a37575a387937531
private theorem box27686_20_gram667_checked : box27686_20_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram666_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram667_run (by decide +kernel)

private def box27686_20_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram666_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573a2735273537132a0b3a9b7a8b3988793a983a273a34132a0a9409740a273a073907375a1a4714371703132a0))).map Grid.toRows)
private def box27686_20_gram668_run0 : Option (Grid 12) := box27686_20_gram668_run0Rows.map Grid.ofRows
private theorem box27686_20_gram668_run0_eq : (box27686_20_gram666_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573a2735273537132a0b3a9b7a8b3988793a983a273a34132a0a9409740a273a073907375a1a4714371703132a0)) = box27686_20_gram668_run0 := by decide +kernel

private theorem box27686_20_gram668_run : box27686_20_gram666_right.bind (run row27686Orientation.signs 26 0x52b6b2a3ba83b573a2735273537132a0b3a9b7a8b3988793a983a273a34132a0a9409740a273a073907375a1a4714371703132a0) = box27686_20_gram668_run0 :=
  box27686_20_gram668_run0_eq

def box27686_20_gram668 : Tree 12 := .close 26 0x52b6b2a3ba83b573a2735273537132a0b3a9b7a8b3988793a983a273a34132a0a9409740a273a073907375a1a4714371703132a0
private theorem box27686_20_gram668_checked : box27686_20_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram666_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram668_run (by decide +kernel)

def box27686_20_gram666 : Tree 12 := .split 3 0xa273a051a341 1 7 (-124882126077964) box27686_20_gram667 box27686_20_gram668
private theorem box27686_20_gram666_checked : box27686_20_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram664_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram666_run box27686_20_gram666_left_eq box27686_20_gram666_right_eq box27686_20_gram667_checked box27686_20_gram668_checked

def box27686_20_gram664 : Tree 12 := .split 14 0x98738793907340319840974084a787a3879384938073437170319840 1 10 (150397822255976) box27686_20_gram665 box27686_20_gram666
private theorem box27686_20_gram664_checked : box27686_20_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram663_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram664_run box27686_20_gram664_left_eq box27686_20_gram664_right_eq box27686_20_gram665_checked box27686_20_gram666_checked

private def box27686_20_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram663_right.bind (run row27686Orientation.signs 24 0x973173a8a375917497a375a38793a9839873a3419840974084a7a37575a3879384939073807353714371753170319840))).map Grid.toRows)
private def box27686_20_gram669_run0 : Option (Grid 12) := box27686_20_gram669_run0Rows.map Grid.ofRows
private theorem box27686_20_gram669_run0_eq : (box27686_20_gram663_right.bind (run row27686Orientation.signs 24 0x973173a8a375917497a375a38793a9839873a3419840974084a7a37575a3879384939073807353714371753170319840)) = box27686_20_gram669_run0 := by decide +kernel

private theorem box27686_20_gram669_run : box27686_20_gram663_right.bind (run row27686Orientation.signs 24 0x973173a8a375917497a375a38793a9839873a3419840974084a7a37575a3879384939073807353714371753170319840) = box27686_20_gram669_run0 :=
  box27686_20_gram669_run0_eq

def box27686_20_gram669 : Tree 12 := .close 24 0x973173a8a375917497a375a38793a9839873a3419840974084a7a37575a3879384939073807353714371753170319840
private theorem box27686_20_gram669_checked : box27686_20_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram669_run (by decide +kernel)

def box27686_20_gram663 : Tree 12 := .split 26 0x84a7879398408493984084a7849398a3a9409740907370515031974087a380a3a07353717051a3414031507375a1a47143717031 3 7 (29467159600769) box27686_20_gram664 box27686_20_gram669
private theorem box27686_20_gram663_checked : box27686_20_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram663_run box27686_20_gram663_left_eq box27686_20_gram663_right_eq box27686_20_gram664_checked box27686_20_gram669_checked

def box27686_20_gram661 : Tree 12 := .split 2 0x43515471 1 7 (-133727912643149) box27686_20_gram662 box27686_20_gram663
private theorem box27686_20_gram661_checked : box27686_20_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram661_run box27686_20_gram661_left_eq box27686_20_gram661_right_eq box27686_20_gram662_checked box27686_20_gram663_checked

def box27686_20_gram655 : Tree 12 := .split 1 0x7031 1 10 (138943994674910) box27686_20_gram656 box27686_20_gram661
private theorem box27686_20_gram655_checked : box27686_20_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram654_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram655_run box27686_20_gram655_left_eq box27686_20_gram655_right_eq box27686_20_gram656_checked box27686_20_gram661_checked

private def box27686_20_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram654_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_20_gram670_run0 : Option (Grid 12) := box27686_20_gram670_run0Rows.map Grid.ofRows
private theorem box27686_20_gram670_run0_eq : (box27686_20_gram654_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_20_gram670_run0 := by decide +kernel

private theorem box27686_20_gram670_run : box27686_20_gram654_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_20_gram670_run0 :=
  box27686_20_gram670_run0_eq

private def box27686_20_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram670_run0 0 0 1 10 (138943994674910) false).map Grid.toRows)
private def box27686_20_gram670_left : Option (Grid 12) := box27686_20_gram670_leftRows.map Grid.ofRows
private theorem box27686_20_gram670_left_eq : splitChild? row27686Orientation.signs box27686_20_gram670_run0 0 0 1 10 (138943994674910) false = box27686_20_gram670_left := by decide +kernel

private def box27686_20_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram670_run0 0 0 1 10 (138943994674910) true).map Grid.toRows)
private def box27686_20_gram670_right : Option (Grid 12) := box27686_20_gram670_rightRows.map Grid.ofRows
private theorem box27686_20_gram670_right_eq : splitChild? row27686Orientation.signs box27686_20_gram670_run0 0 0 1 10 (138943994674910) true = box27686_20_gram670_right := by decide +kernel

private def box27686_20_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram670_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051))).map Grid.toRows)
private def box27686_20_gram671_run0 : Option (Grid 12) := box27686_20_gram671_run0Rows.map Grid.ofRows
private theorem box27686_20_gram671_run0_eq : (box27686_20_gram670_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051)) = box27686_20_gram671_run0 := by decide +kernel

private theorem box27686_20_gram671_run : box27686_20_gram670_left.bind (run row27686Orientation.signs 4 0x435175a154a1a051) = box27686_20_gram671_run0 :=
  box27686_20_gram671_run0_eq

private def box27686_20_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram671_run0 0 0 1 7 (-133727912643149) false).map Grid.toRows)
private def box27686_20_gram671_left : Option (Grid 12) := box27686_20_gram671_leftRows.map Grid.ofRows
private theorem box27686_20_gram671_left_eq : splitChild? row27686Orientation.signs box27686_20_gram671_run0 0 0 1 7 (-133727912643149) false = box27686_20_gram671_left := by decide +kernel

private def box27686_20_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram671_run0 0 0 1 7 (-133727912643149) true).map Grid.toRows)
private def box27686_20_gram671_right : Option (Grid 12) := box27686_20_gram671_rightRows.map Grid.ofRows
private theorem box27686_20_gram671_right_eq : splitChild? row27686Orientation.signs box27686_20_gram671_run0 0 0 1 7 (-133727912643149) true = box27686_20_gram671_right := by decide +kernel

private def box27686_20_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram671_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_20_gram672_run0 : Option (Grid 12) := box27686_20_gram672_run0Rows.map Grid.ofRows
private theorem box27686_20_gram672_run0_eq : (box27686_20_gram671_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_20_gram672_run0 := by decide +kernel

private theorem box27686_20_gram672_run : box27686_20_gram671_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_20_gram672_run0 :=
  box27686_20_gram672_run0_eq

def box27686_20_gram672 : Tree 12 := .close 2 0xa7517531
private theorem box27686_20_gram672_checked : box27686_20_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram671_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram672_run (by decide +kernel)

private def box27686_20_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram671_right.bind (run row27686Orientation.signs 20 0xa094a98398a0a940984084a7a37587a380a38493a983a07353714351a341a37575a154a1a4714371))).map Grid.toRows)
private def box27686_20_gram673_run0 : Option (Grid 12) := box27686_20_gram673_run0Rows.map Grid.ofRows
private theorem box27686_20_gram673_run0_eq : (box27686_20_gram671_right.bind (run row27686Orientation.signs 20 0xa094a98398a0a940984084a7a37587a380a38493a983a07353714351a341a37575a154a1a4714371)) = box27686_20_gram673_run0 := by decide +kernel

private theorem box27686_20_gram673_run : box27686_20_gram671_right.bind (run row27686Orientation.signs 20 0xa094a98398a0a940984084a7a37587a380a38493a983a07353714351a341a37575a154a1a4714371) = box27686_20_gram673_run0 :=
  box27686_20_gram673_run0_eq

def box27686_20_gram673 : Tree 12 := .close 20 0xa094a98398a0a940984084a7a37587a380a38493a983a07353714351a341a37575a154a1a4714371
private theorem box27686_20_gram673_checked : box27686_20_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram671_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram673_run (by decide +kernel)

def box27686_20_gram671 : Tree 12 := .split 4 0x435175a154a1a051 1 7 (-133727912643149) box27686_20_gram672 box27686_20_gram673
private theorem box27686_20_gram671_checked : box27686_20_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram670_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram671_run box27686_20_gram671_left_eq box27686_20_gram671_right_eq box27686_20_gram672_checked box27686_20_gram673_checked

private def box27686_20_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram670_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_20_gram674_run0 : Option (Grid 12) := box27686_20_gram674_run0Rows.map Grid.ofRows
private theorem box27686_20_gram674_run0_eq : (box27686_20_gram670_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_20_gram674_run0 := by decide +kernel

private theorem box27686_20_gram674_run : box27686_20_gram670_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_20_gram674_run0 :=
  box27686_20_gram674_run0_eq

def box27686_20_gram674 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_20_gram674_checked : box27686_20_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram674_run (by decide +kernel)

def box27686_20_gram670 : Tree 12 := .split 3 0x507375317031 1 10 (138943994674910) box27686_20_gram671 box27686_20_gram674
private theorem box27686_20_gram670_checked : box27686_20_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram654_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram670_run box27686_20_gram670_left_eq box27686_20_gram670_right_eq box27686_20_gram671_checked box27686_20_gram674_checked

def box27686_20_gram654 : Tree 12 := .split 4 0xa97475a1a4719741 3 7 (41347146304805) box27686_20_gram655 box27686_20_gram670
private theorem box27686_20_gram654_checked : box27686_20_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram652_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram654_run box27686_20_gram654_left_eq box27686_20_gram654_right_eq box27686_20_gram655_checked box27686_20_gram670_checked

def box27686_20_gram652 : Tree 12 := .split 0 0x0 1 7 (-151419485773518) box27686_20_gram653 box27686_20_gram654
private theorem box27686_20_gram652_checked : box27686_20_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram652_run box27686_20_gram652_left_eq box27686_20_gram652_right_eq box27686_20_gram653_checked box27686_20_gram654_checked

private def box27686_20_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram651_right.bind (run row27686Orientation.signs 32 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35171535371735175a371535371a35175a371535371715373519741954175a39173735175a3a351a931))).map Grid.toRows)
private def box27686_20_gram675_run0 : Option (Grid 12) := box27686_20_gram675_run0Rows.map Grid.ofRows
private theorem box27686_20_gram675_run0_eq : (box27686_20_gram651_right.bind (run row27686Orientation.signs 32 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35171535371735175a371535371a35175a371535371715373519741954175a39173735175a3a351a931)) = box27686_20_gram675_run0 := by decide +kernel

private def box27686_20_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram675_run0.bind (run row27686Orientation.signs 19 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a37153))).map Grid.toRows)
private def box27686_20_gram675_run32 : Option (Grid 12) := box27686_20_gram675_run32Rows.map Grid.ofRows
private theorem box27686_20_gram675_run32_eq : (box27686_20_gram675_run0.bind (run row27686Orientation.signs 19 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a37153)) = box27686_20_gram675_run32 := by decide +kernel

private theorem box27686_20_gram675_run : box27686_20_gram651_right.bind (run row27686Orientation.signs 51 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35171535371735175a371535371a35175a371535371715373519741954175a39173735175a3a351a931) = box27686_20_gram675_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35171535371735175a371535371a35175a371535371715373519741954175a39173735175a3a351a931 box27686_20_gram675_run0_eq (box27686_20_gram675_run32_eq)

private def box27686_20_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram675_run32 0 0 1 10 (184759304999174) false).map Grid.toRows)
private def box27686_20_gram675_left : Option (Grid 12) := box27686_20_gram675_leftRows.map Grid.ofRows
private theorem box27686_20_gram675_left_eq : splitChild? row27686Orientation.signs box27686_20_gram675_run32 0 0 1 10 (184759304999174) false = box27686_20_gram675_left := by decide +kernel

private def box27686_20_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram675_run32 0 0 1 10 (184759304999174) true).map Grid.toRows)
private def box27686_20_gram675_right : Option (Grid 12) := box27686_20_gram675_rightRows.map Grid.ofRows
private theorem box27686_20_gram675_right_eq : splitChild? row27686Orientation.signs box27686_20_gram675_run32 0 0 1 10 (184759304999174) true = box27686_20_gram675_right := by decide +kernel

private def box27686_20_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram675_left.bind (run row27686Orientation.signs 32 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a371535371a351735175a371535371a3517351a94075a37153a4715371a351735175a371535371a351735175a371535371a351735175a3715380a15371a3517351a051))).map Grid.toRows)
private def box27686_20_gram676_run0 : Option (Grid 12) := box27686_20_gram676_run0Rows.map Grid.ofRows
private theorem box27686_20_gram676_run0_eq : (box27686_20_gram675_left.bind (run row27686Orientation.signs 32 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a371535371a351735175a371535371a3517351a94075a37153a4715371a351735175a371535371a351735175a371535371a351735175a3715380a15371a3517351a051)) = box27686_20_gram676_run0 := by decide +kernel

private def box27686_20_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram676_run0.bind (run row27686Orientation.signs 32 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a37153))).map Grid.toRows)
private def box27686_20_gram676_run32 : Option (Grid 12) := box27686_20_gram676_run32Rows.map Grid.ofRows
private theorem box27686_20_gram676_run32_eq : (box27686_20_gram676_run0.bind (run row27686Orientation.signs 32 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a37153)) = box27686_20_gram676_run32 := by decide +kernel

private def box27686_20_gram676_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram676_run32.bind (run row27686Orientation.signs 27 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a07371535471))).map Grid.toRows)
private def box27686_20_gram676_run64 : Option (Grid 12) := box27686_20_gram676_run64Rows.map Grid.ofRows
private theorem box27686_20_gram676_run64_eq : (box27686_20_gram676_run32.bind (run row27686Orientation.signs 27 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a07371535471)) = box27686_20_gram676_run64 := by decide +kernel

private theorem box27686_20_gram676_run : box27686_20_gram675_left.bind (run row27686Orientation.signs 91 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a371535371a351735175a371535371a3517351a94075a37153a4715371a351735175a371535371a351735175a371535371a351735175a3715380a15371a3517351a051) = box27686_20_gram676_run64 :=
  run_from_eq row27686Orientation.signs 32 59 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a371535371a351735175a371535371a3517351a94075a37153a4715371a351735175a371535371a351735175a371535371a351735175a3715380a15371a3517351a051 box27686_20_gram676_run0_eq (run_from_eq row27686Orientation.signs 32 27 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a37153 box27686_20_gram676_run32_eq (box27686_20_gram676_run64_eq))

private def box27686_20_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram676_run64 0 0 1 7 (-129699913442654) false).map Grid.toRows)
private def box27686_20_gram676_left : Option (Grid 12) := box27686_20_gram676_leftRows.map Grid.ofRows
private theorem box27686_20_gram676_left_eq : splitChild? row27686Orientation.signs box27686_20_gram676_run64 0 0 1 7 (-129699913442654) false = box27686_20_gram676_left := by decide +kernel

private def box27686_20_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram676_run64 0 0 1 7 (-129699913442654) true).map Grid.toRows)
private def box27686_20_gram676_right : Option (Grid 12) := box27686_20_gram676_rightRows.map Grid.ofRows
private theorem box27686_20_gram676_right_eq : splitChild? row27686Orientation.signs box27686_20_gram676_run64 0 0 1 7 (-129699913442654) true = box27686_20_gram676_right := by decide +kernel

private def box27686_20_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram676_left.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_20_gram677_run0 : Option (Grid 12) := box27686_20_gram677_run0Rows.map Grid.ofRows
private theorem box27686_20_gram677_run0_eq : (box27686_20_gram676_left.bind (run row27686Orientation.signs 1 0x7531)) = box27686_20_gram677_run0 := by decide +kernel

private theorem box27686_20_gram677_run : box27686_20_gram676_left.bind (run row27686Orientation.signs 1 0x7531) = box27686_20_gram677_run0 :=
  box27686_20_gram677_run0_eq

def box27686_20_gram677 : Tree 12 := .close 1 0x7531
private theorem box27686_20_gram677_checked : box27686_20_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram676_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram677_run (by decide +kernel)

private def box27686_20_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram676_right.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a073907354715371a3517351a0517051543170315031403132a097404375a17587a375a38793a273a0739073547153714371a3517351705170315031403132a098409740))).map Grid.toRows)
private def box27686_20_gram678_run0 : Option (Grid 12) := box27686_20_gram678_run0Rows.map Grid.ofRows
private theorem box27686_20_gram678_run0_eq : (box27686_20_gram676_right.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a073907354715371a3517351a0517051543170315031403132a097404375a17587a375a38793a273a0739073547153714371a3517351705170315031403132a098409740)) = box27686_20_gram678_run0 := by decide +kernel

private def box27686_20_gram678_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram678_run0.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a0739073))).map Grid.toRows)
private def box27686_20_gram678_run32 : Option (Grid 12) := box27686_20_gram678_run32Rows.map Grid.ofRows
private theorem box27686_20_gram678_run32_eq : (box27686_20_gram678_run0.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a0739073)) = box27686_20_gram678_run32 := by decide +kernel

private def box27686_20_gram678_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram678_run32.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a175))).map Grid.toRows)
private def box27686_20_gram678_run64 : Option (Grid 12) := box27686_20_gram678_run64Rows.map Grid.ofRows
private theorem box27686_20_gram678_run64_eq : (box27686_20_gram678_run32.bind (run row27686Orientation.signs 32 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a175)) = box27686_20_gram678_run64 := by decide +kernel

private def box27686_20_gram678_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram678_run64.bind (run row27686Orientation.signs 20 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b398))).map Grid.toRows)
private def box27686_20_gram678_run96 : Option (Grid 12) := box27686_20_gram678_run96Rows.map Grid.ofRows
private theorem box27686_20_gram678_run96_eq : (box27686_20_gram678_run64.bind (run row27686Orientation.signs 20 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b398)) = box27686_20_gram678_run96 := by decide +kernel

private theorem box27686_20_gram678_run : box27686_20_gram676_right.bind (run row27686Orientation.signs 116 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a073907354715371a3517351a0517051543170315031403132a097404375a17587a375a38793a273a0739073547153714371a3517351705170315031403132a098409740) = box27686_20_gram678_run96 :=
  run_from_eq row27686Orientation.signs 32 84 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a073907354715371a3517351a0517051543170315031403132a097404375a17587a375a38793a273a0739073547153714371a3517351705170315031403132a098409740 box27686_20_gram678_run0_eq (run_from_eq row27686Orientation.signs 32 52 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a0739073 box27686_20_gram678_run32_eq (run_from_eq row27686Orientation.signs 32 20 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a175 box27686_20_gram678_run64_eq (box27686_20_gram678_run96_eq)))

def box27686_20_gram678 : Tree 12 := .close 116 0xb795b78587a375a3b573957385738753b7325371a351735132a0974085b9b3a9a9b895b8b7a8b39885a7b375b26587a375a38793ba83b783a9739873b57395738573a2735273a07390735371a3517351a051705170315031403132a09740b7a8b3a8b3984375a17587a375a38793ba83b7839873a273a073907354715371a3517351a0517051543170315031403132a09740b3a8b3984375a17587a375a387939873a273a073907354715371a3517351a0517051543170315031403132a097404375a17587a375a38793a273a0739073547153714371a3517351705170315031403132a098409740
private theorem box27686_20_gram678_checked : box27686_20_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram676_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram678_run (by decide +kernel)

def box27686_20_gram676 : Tree 12 := .split 91 0x84a7a475437587a375a380a370a38493a27354715371a35173517031403132a0984084a7a475437587a375a38493a273a073715354715371a351735170314031437575a3715354715371a351735198a375a371535371a351735175a371535371a351735175a380a3a07371535371a351735175a371535371a351735175a371535371a3517351a94075a37153a4715371a351735175a371535371a351735175a371535371a351735175a3715380a15371a3517351a051 1 7 (-129699913442654) box27686_20_gram677 box27686_20_gram678
private theorem box27686_20_gram676_checked : box27686_20_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram675_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram676_run box27686_20_gram676_left_eq box27686_20_gram676_right_eq box27686_20_gram677_checked box27686_20_gram678_checked

private def box27686_20_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram675_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_20_gram679_run0 : Option (Grid 12) := box27686_20_gram679_run0Rows.map Grid.ofRows
private theorem box27686_20_gram679_run0_eq : (box27686_20_gram675_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_20_gram679_run0 := by decide +kernel

private theorem box27686_20_gram679_run : box27686_20_gram675_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_20_gram679_run0 :=
  box27686_20_gram679_run0_eq

def box27686_20_gram679 : Tree 12 := .close 1 0xa031
private theorem box27686_20_gram679_checked : box27686_20_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram679_run (by decide +kernel)

def box27686_20_gram675 : Tree 12 := .split 51 0x75a3507371535371a3517351703175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a351735175a371535371a35171535371735175a371535371a35175a371535371715373519741954175a39173735175a3a351a931 1 10 (184759304999174) box27686_20_gram676 box27686_20_gram679
private theorem box27686_20_gram675_checked : box27686_20_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram651_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram675_run box27686_20_gram675_left_eq box27686_20_gram675_right_eq box27686_20_gram676_checked box27686_20_gram679_checked

def box27686_20_gram651 : Tree 12 := .split 0 0x0 1 10 (161851649837042) box27686_20_gram652 box27686_20_gram675
private theorem box27686_20_gram651_checked : box27686_20_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram650_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram651_run box27686_20_gram651_left_eq box27686_20_gram651_right_eq box27686_20_gram652_checked box27686_20_gram675_checked

private def box27686_20_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram650_right.bind (run row27686Orientation.signs 4 0x71a5713232717531))).map Grid.toRows)
private def box27686_20_gram680_run0 : Option (Grid 12) := box27686_20_gram680_run0Rows.map Grid.ofRows
private theorem box27686_20_gram680_run0_eq : (box27686_20_gram650_right.bind (run row27686Orientation.signs 4 0x71a5713232717531)) = box27686_20_gram680_run0 := by decide +kernel

private theorem box27686_20_gram680_run : box27686_20_gram650_right.bind (run row27686Orientation.signs 4 0x71a5713232717531) = box27686_20_gram680_run0 :=
  box27686_20_gram680_run0_eq

def box27686_20_gram680 : Tree 12 := .close 4 0x71a5713232717531
private theorem box27686_20_gram680_checked : box27686_20_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram650_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram680_run (by decide +kernel)

def box27686_20_gram650 : Tree 12 := .split 0 0x0 3 7 (65107119712877) box27686_20_gram651 box27686_20_gram680
theorem box27686_20_gram650_checked : box27686_20_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram614_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram650_run box27686_20_gram650_left_eq box27686_20_gram650_right_eq box27686_20_gram651_checked box27686_20_gram680_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
