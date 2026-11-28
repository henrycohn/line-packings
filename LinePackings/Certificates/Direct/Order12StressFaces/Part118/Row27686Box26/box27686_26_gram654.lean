module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram642_right.bind (run row27686Orientation.signs 12 0x403163203210849321739853954360725471537143717031))).map Grid.toRows)
private def box27686_26_gram654_run0 : Option (Grid 12) := box27686_26_gram654_run0Rows.map Grid.ofRows
private theorem box27686_26_gram654_run0_eq : (box27686_26_gram642_right.bind (run row27686Orientation.signs 12 0x403163203210849321739853954360725471537143717031)) = box27686_26_gram654_run0 := by decide +kernel

private theorem box27686_26_gram654_run : box27686_26_gram642_right.bind (run row27686Orientation.signs 12 0x403163203210849321739853954360725471537143717031) = box27686_26_gram654_run0 :=
  box27686_26_gram654_run0_eq

private def box27686_26_gram654_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram654_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram654_left : Option (Grid 12) := box27686_26_gram654_leftRows.map Grid.ofRows
private theorem box27686_26_gram654_left_eq : splitChild? row27686Orientation.signs box27686_26_gram654_run0 0 0 1 10 (129440497827532) false = box27686_26_gram654_left := by decide +kernel

private def box27686_26_gram654_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram654_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram654_right : Option (Grid 12) := box27686_26_gram654_rightRows.map Grid.ofRows
private theorem box27686_26_gram654_right_eq : splitChild? row27686Orientation.signs box27686_26_gram654_run0 0 0 1 10 (129440497827532) true = box27686_26_gram654_right := by decide +kernel

private def box27686_26_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram654_left.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_26_gram655_run0 : Option (Grid 12) := box27686_26_gram655_run0Rows.map Grid.ofRows
private theorem box27686_26_gram655_run0_eq : (box27686_26_gram654_left.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_26_gram655_run0 := by decide +kernel

private theorem box27686_26_gram655_run : box27686_26_gram654_left.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_26_gram655_run0 :=
  box27686_26_gram655_run0_eq

private def box27686_26_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram655_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram655_left : Option (Grid 12) := box27686_26_gram655_leftRows.map Grid.ofRows
private theorem box27686_26_gram655_left_eq : splitChild? row27686Orientation.signs box27686_26_gram655_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram655_left := by decide +kernel

private def box27686_26_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram655_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram655_right : Option (Grid 12) := box27686_26_gram655_rightRows.map Grid.ofRows
private theorem box27686_26_gram655_right_eq : splitChild? row27686Orientation.signs box27686_26_gram655_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram655_right := by decide +kernel

private def box27686_26_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram655_left.bind (run row27686Orientation.signs 32 0x632198402130321061a5849352732173a6537653321021736352984021303210849352732173a940984091402130321021738073904384715371a04140312130321087a375a32173a0739143a37143717031))).map Grid.toRows)
private def box27686_26_gram656_run0 : Option (Grid 12) := box27686_26_gram656_run0Rows.map Grid.ofRows
private theorem box27686_26_gram656_run0_eq : (box27686_26_gram655_left.bind (run row27686Orientation.signs 32 0x632198402130321061a5849352732173a6537653321021736352984021303210849352732173a940984091402130321021738073904384715371a04140312130321087a375a32173a0739143a37143717031)) = box27686_26_gram656_run0 := by decide +kernel

private def box27686_26_gram656_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram656_run0.bind (run row27686Orientation.signs 9 0x632198402130321061a5849352732173a653))).map Grid.toRows)
private def box27686_26_gram656_run32 : Option (Grid 12) := box27686_26_gram656_run32Rows.map Grid.ofRows
private theorem box27686_26_gram656_run32_eq : (box27686_26_gram656_run0.bind (run row27686Orientation.signs 9 0x632198402130321061a5849352732173a653)) = box27686_26_gram656_run32 := by decide +kernel

private theorem box27686_26_gram656_run : box27686_26_gram655_left.bind (run row27686Orientation.signs 41 0x632198402130321061a5849352732173a6537653321021736352984021303210849352732173a940984091402130321021738073904384715371a04140312130321087a375a32173a0739143a37143717031) = box27686_26_gram656_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x632198402130321061a5849352732173a6537653321021736352984021303210849352732173a940984091402130321021738073904384715371a04140312130321087a375a32173a0739143a37143717031 box27686_26_gram656_run0_eq (box27686_26_gram656_run32_eq)

private def box27686_26_gram656_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram656_run32 0 0 1 7 (-78614691540391) false).map Grid.toRows)
private def box27686_26_gram656_left : Option (Grid 12) := box27686_26_gram656_leftRows.map Grid.ofRows
private theorem box27686_26_gram656_left_eq : splitChild? row27686Orientation.signs box27686_26_gram656_run32 0 0 1 7 (-78614691540391) false = box27686_26_gram656_left := by decide +kernel

private def box27686_26_gram656_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram656_run32 0 0 1 7 (-78614691540391) true).map Grid.toRows)
private def box27686_26_gram656_right : Option (Grid 12) := box27686_26_gram656_rightRows.map Grid.ofRows
private theorem box27686_26_gram656_right_eq : splitChild? row27686Orientation.signs box27686_26_gram656_run32 0 0 1 7 (-78614691540391) true = box27686_26_gram656_right := by decide +kernel

private def box27686_26_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram656_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a96592659574a6939753956296526352a9409610321042a761a5a675957497a375a392a390a3a983a27352732173a073a6539543914360726352763275a1a4715471a3715371437170313210))).map Grid.toRows)
private def box27686_26_gram657_run0 : Option (Grid 12) := box27686_26_gram657_run0Rows.map Grid.ofRows
private theorem box27686_26_gram657_run0_eq : (box27686_26_gram656_left.bind (run row27686Orientation.signs 32 0x429696a564a5a695a96592659574a6939753956296526352a9409610321042a761a5a675957497a375a392a390a3a983a27352732173a073a6539543914360726352763275a1a4715471a3715371437170313210)) = box27686_26_gram657_run0 := by decide +kernel

private def box27686_26_gram657_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram657_run0.bind (run row27686Orientation.signs 10 0x429696a564a5a695a96592659574a69397539562))).map Grid.toRows)
private def box27686_26_gram657_run32 : Option (Grid 12) := box27686_26_gram657_run32Rows.map Grid.ofRows
private theorem box27686_26_gram657_run32_eq : (box27686_26_gram657_run0.bind (run row27686Orientation.signs 10 0x429696a564a5a695a96592659574a69397539562)) = box27686_26_gram657_run32 := by decide +kernel

private theorem box27686_26_gram657_run : box27686_26_gram656_left.bind (run row27686Orientation.signs 42 0x429696a564a5a695a96592659574a6939753956296526352a9409610321042a761a5a675957497a375a392a390a3a983a27352732173a073a6539543914360726352763275a1a4715471a3715371437170313210) = box27686_26_gram657_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x429696a564a5a695a96592659574a6939753956296526352a9409610321042a761a5a675957497a375a392a390a3a983a27352732173a073a6539543914360726352763275a1a4715471a3715371437170313210 box27686_26_gram657_run0_eq (box27686_26_gram657_run32_eq)

def box27686_26_gram657 : Tree 12 := .close 42 0x429696a564a5a695a96592659574a6939753956296526352a9409610321042a761a5a675957497a375a392a390a3a983a27352732173a073a6539543914360726352763275a1a4715471a3715371437170313210
private theorem box27686_26_gram657_checked : box27686_26_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram656_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram657_run (by decide +kernel)

private def box27686_26_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram656_right.bind (run row27686Orientation.signs 32 0x429696a564a5a695a96592659574a693a9539753956296526352547153714271a621a94021309610321061a5957475a392a390a3a693a983a27352732173a073954360726352763275a19671a4715471a37153714371973170313210))).map Grid.toRows)
private def box27686_26_gram658_run0 : Option (Grid 12) := box27686_26_gram658_run0Rows.map Grid.ofRows
private theorem box27686_26_gram658_run0_eq : (box27686_26_gram656_right.bind (run row27686Orientation.signs 32 0x429696a564a5a695a96592659574a693a9539753956296526352547153714271a621a94021309610321061a5957475a392a390a3a693a983a27352732173a073954360726352763275a19671a4715471a37153714371973170313210)) = box27686_26_gram658_run0 := by decide +kernel

private def box27686_26_gram658_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram658_run0.bind (run row27686Orientation.signs 14 0x429696a564a5a695a96592659574a693a95397539562965263525471))).map Grid.toRows)
private def box27686_26_gram658_run32 : Option (Grid 12) := box27686_26_gram658_run32Rows.map Grid.ofRows
private theorem box27686_26_gram658_run32_eq : (box27686_26_gram658_run0.bind (run row27686Orientation.signs 14 0x429696a564a5a695a96592659574a693a95397539562965263525471)) = box27686_26_gram658_run32 := by decide +kernel

private theorem box27686_26_gram658_run : box27686_26_gram656_right.bind (run row27686Orientation.signs 46 0x429696a564a5a695a96592659574a693a9539753956296526352547153714271a621a94021309610321061a5957475a392a390a3a693a983a27352732173a073954360726352763275a19671a4715471a37153714371973170313210) = box27686_26_gram658_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x429696a564a5a695a96592659574a693a9539753956296526352547153714271a621a94021309610321061a5957475a392a390a3a693a983a27352732173a073954360726352763275a19671a4715471a37153714371973170313210 box27686_26_gram658_run0_eq (box27686_26_gram658_run32_eq)

def box27686_26_gram658 : Tree 12 := .close 46 0x429696a564a5a695a96592659574a693a9539753956296526352547153714271a621a94021309610321061a5957475a392a390a3a693a983a27352732173a073954360726352763275a19671a4715471a37153714371973170313210
private theorem box27686_26_gram658_checked : box27686_26_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram656_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram658_run (by decide +kernel)

def box27686_26_gram656 : Tree 12 := .split 41 0x632198402130321061a5849352732173a6537653321021736352984021303210849352732173a940984091402130321021738073904384715371a04140312130321087a375a32173a0739143a37143717031 1 7 (-78614691540391) box27686_26_gram657 box27686_26_gram658
private theorem box27686_26_gram656_checked : box27686_26_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram655_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram656_run box27686_26_gram656_left_eq box27686_26_gram656_right_eq box27686_26_gram657_checked box27686_26_gram658_checked

private def box27686_26_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram655_right.bind (run row27686Orientation.signs 25 0x6352984021303210849352732173321021739840213032102173807384715371a9402130321087a375a32173a073a3717031))).map Grid.toRows)
private def box27686_26_gram659_run0 : Option (Grid 12) := box27686_26_gram659_run0Rows.map Grid.ofRows
private theorem box27686_26_gram659_run0_eq : (box27686_26_gram655_right.bind (run row27686Orientation.signs 25 0x6352984021303210849352732173321021739840213032102173807384715371a9402130321087a375a32173a073a3717031)) = box27686_26_gram659_run0 := by decide +kernel

private theorem box27686_26_gram659_run : box27686_26_gram655_right.bind (run row27686Orientation.signs 25 0x6352984021303210849352732173321021739840213032102173807384715371a9402130321087a375a32173a073a3717031) = box27686_26_gram659_run0 :=
  box27686_26_gram659_run0_eq

private def box27686_26_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram659_run0 0 0 1 7 (-78614691540391) false).map Grid.toRows)
private def box27686_26_gram659_left : Option (Grid 12) := box27686_26_gram659_leftRows.map Grid.ofRows
private theorem box27686_26_gram659_left_eq : splitChild? row27686Orientation.signs box27686_26_gram659_run0 0 0 1 7 (-78614691540391) false = box27686_26_gram659_left := by decide +kernel

private def box27686_26_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram659_run0 0 0 1 7 (-78614691540391) true).map Grid.toRows)
private def box27686_26_gram659_right : Option (Grid 12) := box27686_26_gram659_rightRows.map Grid.ofRows
private theorem box27686_26_gram659_right_eq : splitChild? row27686Orientation.signs box27686_26_gram659_run0 0 0 1 7 (-78614691540391) true = box27686_26_gram659_right := by decide +kernel

private def box27686_26_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram659_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a983a27352739543956263525471a94098409610321061a592a390a3a983a27352732173a0738073a65391436072763275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_26_gram660_run0 : Option (Grid 12) := box27686_26_gram660_run0Rows.map Grid.ofRows
private theorem box27686_26_gram660_run0_eq : (box27686_26_gram659_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a983a27352739543956263525471a94098409610321061a592a390a3a983a27352732173a0738073a65391436072763275a1a471a3715371437170313210)) = box27686_26_gram660_run0 := by decide +kernel

private def box27686_26_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram660_run0.bind (run row27686Orientation.signs 4 0x529696a5a67592a3))).map Grid.toRows)
private def box27686_26_gram660_run32 : Option (Grid 12) := box27686_26_gram660_run32Rows.map Grid.ofRows
private theorem box27686_26_gram660_run32_eq : (box27686_26_gram660_run0.bind (run row27686Orientation.signs 4 0x529696a5a67592a3)) = box27686_26_gram660_run32 := by decide +kernel

private theorem box27686_26_gram660_run : box27686_26_gram659_left.bind (run row27686Orientation.signs 36 0x529696a5a67592a3a693a983a27352739543956263525471a94098409610321061a592a390a3a983a27352732173a0738073a65391436072763275a1a471a3715371437170313210) = box27686_26_gram660_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x529696a5a67592a3a693a983a27352739543956263525471a94098409610321061a592a390a3a983a27352732173a0738073a65391436072763275a1a471a3715371437170313210 box27686_26_gram660_run0_eq (box27686_26_gram660_run32_eq)

def box27686_26_gram660 : Tree 12 := .close 36 0x529696a5a67592a3a693a983a27352739543956263525471a94098409610321061a592a390a3a983a27352732173a0738073a65391436072763275a1a471a3715371437170313210
private theorem box27686_26_gram660_checked : box27686_26_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram659_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram660_run (by decide +kernel)

private def box27686_26_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram659_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a983954395629652635254719650a94098409610321061a5a675957497a392a390a380a3a983a27352732173a0735073a653954391436072763275a1a4715471a3715371437170313210))).map Grid.toRows)
private def box27686_26_gram661_run0 : Option (Grid 12) := box27686_26_gram661_run0Rows.map Grid.ofRows
private theorem box27686_26_gram661_run0_eq : (box27686_26_gram659_right.bind (run row27686Orientation.signs 32 0x529696a592a3a693a983954395629652635254719650a94098409610321061a5a675957497a392a390a380a3a983a27352732173a0735073a653954391436072763275a1a4715471a3715371437170313210)) = box27686_26_gram661_run0 := by decide +kernel

private def box27686_26_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram661_run0.bind (run row27686Orientation.signs 9 0x529696a592a3a693a9839543956296526352))).map Grid.toRows)
private def box27686_26_gram661_run32 : Option (Grid 12) := box27686_26_gram661_run32Rows.map Grid.ofRows
private theorem box27686_26_gram661_run32_eq : (box27686_26_gram661_run0.bind (run row27686Orientation.signs 9 0x529696a592a3a693a9839543956296526352)) = box27686_26_gram661_run32 := by decide +kernel

private theorem box27686_26_gram661_run : box27686_26_gram659_right.bind (run row27686Orientation.signs 41 0x529696a592a3a693a983954395629652635254719650a94098409610321061a5a675957497a392a390a380a3a983a27352732173a0735073a653954391436072763275a1a4715471a3715371437170313210) = box27686_26_gram661_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x529696a592a3a693a983954395629652635254719650a94098409610321061a5a675957497a392a390a380a3a983a27352732173a0735073a653954391436072763275a1a4715471a3715371437170313210 box27686_26_gram661_run0_eq (box27686_26_gram661_run32_eq)

def box27686_26_gram661 : Tree 12 := .close 41 0x529696a592a3a693a983954395629652635254719650a94098409610321061a5a675957497a392a390a380a3a983a27352732173a0735073a653954391436072763275a1a4715471a3715371437170313210
private theorem box27686_26_gram661_checked : box27686_26_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram659_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram661_run (by decide +kernel)

def box27686_26_gram659 : Tree 12 := .split 25 0x6352984021303210849352732173321021739840213032102173807384715371a9402130321087a375a32173a073a3717031 1 7 (-78614691540391) box27686_26_gram660 box27686_26_gram661
private theorem box27686_26_gram659_checked : box27686_26_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram655_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram659_run box27686_26_gram659_left_eq box27686_26_gram659_right_eq box27686_26_gram660_checked box27686_26_gram661_checked

def box27686_26_gram655 : Tree 12 := .split 3 0x87a175a1a471 3 7 (-21164083243294) box27686_26_gram656 box27686_26_gram659
private theorem box27686_26_gram655_checked : box27686_26_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram654_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram655_run box27686_26_gram655_left_eq box27686_26_gram655_right_eq box27686_26_gram656_checked box27686_26_gram659_checked

private def box27686_26_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram654_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217384712130321087a375a1a471a3712130))).map Grid.toRows)
private def box27686_26_gram662_run0 : Option (Grid 12) := box27686_26_gram662_run0Rows.map Grid.ofRows
private theorem box27686_26_gram662_run0_eq : (box27686_26_gram654_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217384712130321087a375a1a471a3712130)) = box27686_26_gram662_run0 := by decide +kernel

private theorem box27686_26_gram662_run : box27686_26_gram654_right.bind (run row27686Orientation.signs 14 0x21303210217321303210217384712130321087a375a1a471a3712130) = box27686_26_gram662_run0 :=
  box27686_26_gram662_run0_eq

private def box27686_26_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram662_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram662_left : Option (Grid 12) := box27686_26_gram662_leftRows.map Grid.ofRows
private theorem box27686_26_gram662_left_eq : splitChild? row27686Orientation.signs box27686_26_gram662_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram662_left := by decide +kernel

private def box27686_26_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram662_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram662_right : Option (Grid 12) := box27686_26_gram662_rightRows.map Grid.ofRows
private theorem box27686_26_gram662_right_eq : splitChild? row27686Orientation.signs box27686_26_gram662_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram662_right := by decide +kernel

private def box27686_26_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram662_left.bind (run row27686Orientation.signs 32 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610321061a590a38493a2735273817321738073a6536352605284715371a03150314031a94098402130321087a375a352732173a07380739143a371537143717031))).map Grid.toRows)
private def box27686_26_gram663_run0 : Option (Grid 12) := box27686_26_gram663_run0Rows.map Grid.ofRows
private theorem box27686_26_gram663_run0_eq : (box27686_26_gram662_left.bind (run row27686Orientation.signs 32 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610321061a590a38493a2735273817321738073a6536352605284715371a03150314031a94098402130321087a375a352732173a07380739143a371537143717031)) = box27686_26_gram663_run0 := by decide +kernel

private def box27686_26_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram663_run0.bind (run row27686Orientation.signs 32 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610))).map Grid.toRows)
private def box27686_26_gram663_run32 : Option (Grid 12) := box27686_26_gram663_run32Rows.map Grid.ofRows
private theorem box27686_26_gram663_run32_eq : (box27686_26_gram663_run0.bind (run row27686Orientation.signs 32 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610)) = box27686_26_gram663_run32 := by decide +kernel

private def box27686_26_gram663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram663_run32.bind (run row27686Orientation.signs 8 0x63a996b898b69873a953956263529741))).map Grid.toRows)
private def box27686_26_gram663_run64 : Option (Grid 12) := box27686_26_gram663_run64Rows.map Grid.ofRows
private theorem box27686_26_gram663_run64_eq : (box27686_26_gram663_run32.bind (run row27686Orientation.signs 8 0x63a996b898b69873a953956263529741)) = box27686_26_gram663_run64 := by decide +kernel

private theorem box27686_26_gram663_run : box27686_26_gram662_left.bind (run row27686Orientation.signs 72 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610321061a590a38493a2735273817321738073a6536352605284715371a03150314031a94098402130321087a375a352732173a07380739143a371537143717031) = box27686_26_gram663_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610321061a590a38493a2735273817321738073a6536352605284715371a03150314031a94098402130321087a375a352732173a07380739143a371537143717031 box27686_26_gram663_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610 box27686_26_gram663_run32_eq (box27686_26_gram663_run64_eq))

def box27686_26_gram663 : Tree 12 := .close 72 0x63a996b898b69873a953956263529741a6218621914021309610321086b961a596a392a390a3a6939873a27382735273817321736352605287a19741504197315031a6216321a9409840914021309610321061a590a38493a2735273817321738073a6536352605284715371a03150314031a94098402130321087a375a352732173a07380739143a371537143717031
private theorem box27686_26_gram663_checked : box27686_26_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram663_run (by decide +kernel)

private def box27686_26_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram662_right.bind (run row27686Orientation.signs 8 0xa9402130321052732173a07350737031))).map Grid.toRows)
private def box27686_26_gram664_run0 : Option (Grid 12) := box27686_26_gram664_run0Rows.map Grid.ofRows
private theorem box27686_26_gram664_run0_eq : (box27686_26_gram662_right.bind (run row27686Orientation.signs 8 0xa9402130321052732173a07350737031)) = box27686_26_gram664_run0 := by decide +kernel

private theorem box27686_26_gram664_run : box27686_26_gram662_right.bind (run row27686Orientation.signs 8 0xa9402130321052732173a07350737031) = box27686_26_gram664_run0 :=
  box27686_26_gram664_run0_eq

private def box27686_26_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram664_run0 0 0 1 7 (-78614691540391) false).map Grid.toRows)
private def box27686_26_gram664_left : Option (Grid 12) := box27686_26_gram664_leftRows.map Grid.ofRows
private theorem box27686_26_gram664_left_eq : splitChild? row27686Orientation.signs box27686_26_gram664_run0 0 0 1 7 (-78614691540391) false = box27686_26_gram664_left := by decide +kernel

private def box27686_26_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram664_run0 0 0 1 7 (-78614691540391) true).map Grid.toRows)
private def box27686_26_gram664_right : Option (Grid 12) := box27686_26_gram664_rightRows.map Grid.ofRows
private theorem box27686_26_gram664_right_eq : splitChild? row27686Orientation.signs box27686_26_gram664_run0 0 0 1 7 (-78614691540391) true = box27686_26_gram664_right := by decide +kernel

private def box27686_26_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram664_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a27352739543956263525471a9409610321061a575a392a390a3a27352732173a073a65391436352605275a1a471a3715371437170313210))).map Grid.toRows)
private def box27686_26_gram665_run0 : Option (Grid 12) := box27686_26_gram665_run0Rows.map Grid.ofRows
private theorem box27686_26_gram665_run0_eq : (box27686_26_gram664_left.bind (run row27686Orientation.signs 32 0x529696a5a67592a3a693a27352739543956263525471a9409610321061a575a392a390a3a27352732173a073a65391436352605275a1a471a3715371437170313210)) = box27686_26_gram665_run0 := by decide +kernel

private def box27686_26_gram665_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram665_run0.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_26_gram665_run32 : Option (Grid 12) := box27686_26_gram665_run32Rows.map Grid.ofRows
private theorem box27686_26_gram665_run32_eq : (box27686_26_gram665_run0.bind (run row27686Orientation.signs 1 0x5296)) = box27686_26_gram665_run32 := by decide +kernel

private theorem box27686_26_gram665_run : box27686_26_gram664_left.bind (run row27686Orientation.signs 33 0x529696a5a67592a3a693a27352739543956263525471a9409610321061a575a392a390a3a27352732173a073a65391436352605275a1a471a3715371437170313210) = box27686_26_gram665_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x529696a5a67592a3a693a27352739543956263525471a9409610321061a575a392a390a3a27352732173a073a65391436352605275a1a471a3715371437170313210 box27686_26_gram665_run0_eq (box27686_26_gram665_run32_eq)

def box27686_26_gram665 : Tree 12 := .close 33 0x529696a5a67592a3a693a27352739543956263525471a9409610321061a575a392a390a3a27352732173a073a65391436352605275a1a471a3715371437170313210
private theorem box27686_26_gram665_checked : box27686_26_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram664_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram665_run (by decide +kernel)

private def box27686_26_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram664_right.bind (run row27686Orientation.signs 28 0x529696a5957492a3a693a27352739753954363525471a621a9409610321061a552732173a073a65391436352605275a1a471a37153714371))).map Grid.toRows)
private def box27686_26_gram666_run0 : Option (Grid 12) := box27686_26_gram666_run0Rows.map Grid.ofRows
private theorem box27686_26_gram666_run0_eq : (box27686_26_gram664_right.bind (run row27686Orientation.signs 28 0x529696a5957492a3a693a27352739753954363525471a621a9409610321061a552732173a073a65391436352605275a1a471a37153714371)) = box27686_26_gram666_run0 := by decide +kernel

private theorem box27686_26_gram666_run : box27686_26_gram664_right.bind (run row27686Orientation.signs 28 0x529696a5957492a3a693a27352739753954363525471a621a9409610321061a552732173a073a65391436352605275a1a471a37153714371) = box27686_26_gram666_run0 :=
  box27686_26_gram666_run0_eq

def box27686_26_gram666 : Tree 12 := .close 28 0x529696a5957492a3a693a27352739753954363525471a621a9409610321061a552732173a073a65391436352605275a1a471a37153714371
private theorem box27686_26_gram666_checked : box27686_26_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram664_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram666_run (by decide +kernel)

def box27686_26_gram664 : Tree 12 := .split 8 0xa9402130321052732173a07350737031 1 7 (-78614691540391) box27686_26_gram665 box27686_26_gram666
private theorem box27686_26_gram664_checked : box27686_26_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram662_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram664_run box27686_26_gram664_left_eq box27686_26_gram664_right_eq box27686_26_gram665_checked box27686_26_gram666_checked

def box27686_26_gram662 : Tree 12 := .split 14 0x21303210217321303210217384712130321087a375a1a471a3712130 3 7 (-21164083243294) box27686_26_gram663 box27686_26_gram664
private theorem box27686_26_gram662_checked : box27686_26_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram654_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram662_run box27686_26_gram662_left_eq box27686_26_gram662_right_eq box27686_26_gram663_checked box27686_26_gram664_checked

def box27686_26_gram654 : Tree 12 := .split 12 0x403163203210849321739853954360725471537143717031 1 10 (129440497827532) box27686_26_gram655 box27686_26_gram662
theorem box27686_26_gram654_checked : box27686_26_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram642_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram654_run box27686_26_gram654_left_eq box27686_26_gram654_right_eq box27686_26_gram655_checked box27686_26_gram662_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
