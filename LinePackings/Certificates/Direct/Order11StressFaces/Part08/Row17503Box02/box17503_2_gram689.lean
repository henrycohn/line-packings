module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram688_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_2_gram689_run0 : Option (Grid 11) := box17503_2_gram689_run0Rows.map Grid.ofRows
private theorem box17503_2_gram689_run0_eq : (box17503_2_gram688_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_2_gram689_run0 := by decide +kernel

private theorem box17503_2_gram689_run : box17503_2_gram688_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_2_gram689_run0 :=
  box17503_2_gram689_run0_eq

private def box17503_2_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram689_run0 0 0 8 10 (-66392500394355) false).map Grid.toRows)
private def box17503_2_gram689_left : Option (Grid 11) := box17503_2_gram689_leftRows.map Grid.ofRows
private theorem box17503_2_gram689_left_eq : splitChild? row17503Orientation.signs box17503_2_gram689_run0 0 0 8 10 (-66392500394355) false = box17503_2_gram689_left := by decide +kernel

private def box17503_2_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram689_run0 0 0 8 10 (-66392500394355) true).map Grid.toRows)
private def box17503_2_gram689_right : Option (Grid 11) := box17503_2_gram689_rightRows.map Grid.ofRows
private theorem box17503_2_gram689_right_eq : splitChild? row17503Orientation.signs box17503_2_gram689_run0 0 0 8 10 (-66392500394355) true = box17503_2_gram689_right := by decide +kernel

private theorem box17503_2_gram690_run : box17503_2_gram689_left.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram689_left :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram689_left

private def box17503_2_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram689_left 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram690_left : Option (Grid 11) := box17503_2_gram690_leftRows.map Grid.ofRows
private theorem box17503_2_gram690_left_eq : splitChild? row17503Orientation.signs box17503_2_gram689_left 0 0 1 8 (170531361739392) false = box17503_2_gram690_left := by decide +kernel

private def box17503_2_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram689_left 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram690_right : Option (Grid 11) := box17503_2_gram690_rightRows.map Grid.ofRows
private theorem box17503_2_gram690_right_eq : splitChild? row17503Orientation.signs box17503_2_gram689_left 0 0 1 8 (170531361739392) true = box17503_2_gram690_right := by decide +kernel

private def box17503_2_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram690_left.bind (run row17503Orientation.signs 3 0xa083a3818031))).map Grid.toRows)
private def box17503_2_gram691_run0 : Option (Grid 11) := box17503_2_gram691_run0Rows.map Grid.ofRows
private theorem box17503_2_gram691_run0_eq : (box17503_2_gram690_left.bind (run row17503Orientation.signs 3 0xa083a3818031)) = box17503_2_gram691_run0 := by decide +kernel

private theorem box17503_2_gram691_run : box17503_2_gram690_left.bind (run row17503Orientation.signs 3 0xa083a3818031) = box17503_2_gram691_run0 :=
  box17503_2_gram691_run0_eq

private def box17503_2_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram691_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram691_left : Option (Grid 11) := box17503_2_gram691_leftRows.map Grid.ofRows
private theorem box17503_2_gram691_left_eq : splitChild? row17503Orientation.signs box17503_2_gram691_run0 0 0 1 10 (105126949014548) false = box17503_2_gram691_left := by decide +kernel

private def box17503_2_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram691_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram691_right : Option (Grid 11) := box17503_2_gram691_rightRows.map Grid.ofRows
private theorem box17503_2_gram691_right_eq : splitChild? row17503Orientation.signs box17503_2_gram691_run0 0 0 1 10 (105126949014548) true = box17503_2_gram691_right := by decide +kernel

private def box17503_2_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram691_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a193814381a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram692_run0 : Option (Grid 11) := box17503_2_gram692_run0Rows.map Grid.ofRows
private theorem box17503_2_gram692_run0_eq : (box17503_2_gram691_left.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a193814381a25151a8918487a384a1a381a081)) = box17503_2_gram692_run0 := by decide +kernel

private def box17503_2_gram692_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram692_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a19381))).map Grid.toRows)
private def box17503_2_gram692_run8 : Option (Grid 11) := box17503_2_gram692_run8Rows.map Grid.ofRows
private theorem box17503_2_gram692_run8_eq : (box17503_2_gram692_run0.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a19381)) = box17503_2_gram692_run8 := by decide +kernel

private def box17503_2_gram692_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram692_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942969276a2857285a97474a197817451))).map Grid.toRows)
private def box17503_2_gram692_run16 : Option (Grid 11) := box17503_2_gram692_run16Rows.map Grid.ofRows
private theorem box17503_2_gram692_run16_eq : (box17503_2_gram692_run8.bind (run row17503Orientation.signs 8 0x9183934242a121a0321021a942969276a2857285a97474a197817451)) = box17503_2_gram692_run16 := by decide +kernel

private def box17503_2_gram692_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram692_run16.bind (run row17503Orientation.signs 6 0x9183934242a121a0321021a9))).map Grid.toRows)
private def box17503_2_gram692_run24 : Option (Grid 11) := box17503_2_gram692_run24Rows.map Grid.ofRows
private theorem box17503_2_gram692_run24_eq : (box17503_2_gram692_run16.bind (run row17503Orientation.signs 6 0x9183934242a121a0321021a9)) = box17503_2_gram692_run24 := by decide +kernel

private theorem box17503_2_gram692_run : box17503_2_gram691_left.bind (run row17503Orientation.signs 30 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a193814381a25151a8918487a384a1a381a081) = box17503_2_gram692_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a193814381a25151a8918487a384a1a381a081 box17503_2_gram692_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a19381 box17503_2_gram692_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9183934242a121a0321021a942969276a2857285a97474a197817451 box17503_2_gram692_run16_eq (box17503_2_gram692_run24_eq)))

def box17503_2_gram692 : Tree 11 := .close 30 0x9183934242a121a0321021a942969276a2857285a97474a197817451425182a0a087918387a175a154a193814381a25151a8918487a384a1a381a081
private theorem box17503_2_gram692_checked : box17503_2_gram692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram691_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram692_run (by decide +kernel)

private def box17503_2_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram691_right.bind (run row17503Orientation.signs 8 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381745187a575a154a1438151a851a484a1))).map Grid.toRows)
private def box17503_2_gram693_run0 : Option (Grid 11) := box17503_2_gram693_run0Rows.map Grid.ofRows
private theorem box17503_2_gram693_run0_eq : (box17503_2_gram691_right.bind (run row17503Orientation.signs 8 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381745187a575a154a1438151a851a484a1)) = box17503_2_gram693_run0 := by decide +kernel

private def box17503_2_gram693_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram693_run0.bind (run row17503Orientation.signs 8 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381))).map Grid.toRows)
private def box17503_2_gram693_run8 : Option (Grid 11) := box17503_2_gram693_run8Rows.map Grid.ofRows
private theorem box17503_2_gram693_run8_eq : (box17503_2_gram693_run0.bind (run row17503Orientation.signs 8 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381)) = box17503_2_gram693_run8 := by decide +kernel

private def box17503_2_gram693_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram693_run8.bind (run row17503Orientation.signs 7 0x9183a9749381a25164a7518797a4))).map Grid.toRows)
private def box17503_2_gram693_run16 : Option (Grid 11) := box17503_2_gram693_run16Rows.map Grid.ofRows
private theorem box17503_2_gram693_run16_eq : (box17503_2_gram693_run8.bind (run row17503Orientation.signs 7 0x9183a9749381a25164a7518797a4)) = box17503_2_gram693_run16 := by decide +kernel

private theorem box17503_2_gram693_run : box17503_2_gram691_right.bind (run row17503Orientation.signs 23 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381745187a575a154a1438151a851a484a1) = box17503_2_gram693_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381745187a575a154a1438151a851a484a1 box17503_2_gram693_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381 box17503_2_gram693_run8_eq (box17503_2_gram693_run16_eq))

private def box17503_2_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram693_run16 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram693_left : Option (Grid 11) := box17503_2_gram693_leftRows.map Grid.ofRows
private theorem box17503_2_gram693_left_eq : splitChild? row17503Orientation.signs box17503_2_gram693_run16 0 0 8 10 (-79303983267753) false = box17503_2_gram693_left := by decide +kernel

private def box17503_2_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram693_run16 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram693_right : Option (Grid 11) := box17503_2_gram693_rightRows.map Grid.ofRows
private theorem box17503_2_gram693_right_eq : splitChild? row17503Orientation.signs box17503_2_gram693_run16 0 0 8 10 (-79303983267753) true = box17503_2_gram693_right := by decide +kernel

private def box17503_2_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram693_left.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a053a851a850a882a5918484a140a1a081))).map Grid.toRows)
private def box17503_2_gram694_run0 : Option (Grid 11) := box17503_2_gram694_run0Rows.map Grid.ofRows
private theorem box17503_2_gram694_run0_eq : (box17503_2_gram693_left.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a053a851a850a882a5918484a140a1a081)) = box17503_2_gram694_run0 := by decide +kernel

private def box17503_2_gram694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram694_run0.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a0))).map Grid.toRows)
private def box17503_2_gram694_run8 : Option (Grid 11) := box17503_2_gram694_run8Rows.map Grid.ofRows
private theorem box17503_2_gram694_run8_eq : (box17503_2_gram694_run0.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a0)) = box17503_2_gram694_run8 := by decide +kernel

private def box17503_2_gram694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram694_run8.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a0))).map Grid.toRows)
private def box17503_2_gram694_run16 : Option (Grid 11) := box17503_2_gram694_run16Rows.map Grid.ofRows
private theorem box17503_2_gram694_run16_eq : (box17503_2_gram694_run8.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a0)) = box17503_2_gram694_run16 := by decide +kernel

private def box17503_2_gram694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram694_run16.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a285))).map Grid.toRows)
private def box17503_2_gram694_run24 : Option (Grid 11) := box17503_2_gram694_run24Rows.map Grid.ofRows
private theorem box17503_2_gram694_run24_eq : (box17503_2_gram694_run16.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a285)) = box17503_2_gram694_run24 := by decide +kernel

private def box17503_2_gram694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram694_run24.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a1))).map Grid.toRows)
private def box17503_2_gram694_run32 : Option (Grid 11) := box17503_2_gram694_run32Rows.map Grid.ofRows
private theorem box17503_2_gram694_run32_eq : (box17503_2_gram694_run24.bind (run row17503Orientation.signs 8 0x904390a24392a0929052a9429342a042a93292a142a190a1)) = box17503_2_gram694_run32 := by decide +kernel

private def box17503_2_gram694_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram694_run32.bind (run row17503Orientation.signs 4 0x904390a24392a092))).map Grid.toRows)
private def box17503_2_gram694_run40 : Option (Grid 11) := box17503_2_gram694_run40Rows.map Grid.ofRows
private theorem box17503_2_gram694_run40_eq : (box17503_2_gram694_run32.bind (run row17503Orientation.signs 4 0x904390a24392a092)) = box17503_2_gram694_run40 := by decide +kernel

private theorem box17503_2_gram694_run : box17503_2_gram693_left.bind (run row17503Orientation.signs 44 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a053a851a850a882a5918484a140a1a081) = box17503_2_gram694_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a053a851a850a882a5918484a140a1a081 box17503_2_gram694_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a0 box17503_2_gram694_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a0 box17503_2_gram694_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a285 box17503_2_gram694_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x904390a24392a0929052a9429342a042a93292a142a190a1 box17503_2_gram694_run32_eq (box17503_2_gram694_run40_eq)))))

def box17503_2_gram694 : Tree 11 := .close 44 0x904390a24392a0929052a9429342a042a93292a142a190a19381a941903121a0324042989276a2859285954391a293817251425182a021a09276a285725182a0a28575a154a182a053a851a850a882a5918484a140a1a081
private theorem box17503_2_gram694_checked : box17503_2_gram694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram693_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram694_run (by decide +kernel)

private def box17503_2_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram693_right.bind (run row17503Orientation.signs 8 0x9183934292a142a12130321021a942969276a2859285a974954354a1978193817251425182a053a851a8a087918487a184a1a081))).map Grid.toRows)
private def box17503_2_gram695_run0 : Option (Grid 11) := box17503_2_gram695_run0Rows.map Grid.ofRows
private theorem box17503_2_gram695_run0_eq : (box17503_2_gram693_right.bind (run row17503Orientation.signs 8 0x9183934292a142a12130321021a942969276a2859285a974954354a1978193817251425182a053a851a8a087918487a184a1a081)) = box17503_2_gram695_run0 := by decide +kernel

private def box17503_2_gram695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram695_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a12130321021a942969276a2859285a974954354a19781938172514251))).map Grid.toRows)
private def box17503_2_gram695_run8 : Option (Grid 11) := box17503_2_gram695_run8Rows.map Grid.ofRows
private theorem box17503_2_gram695_run8_eq : (box17503_2_gram695_run0.bind (run row17503Orientation.signs 8 0x9183934292a142a12130321021a942969276a2859285a974954354a19781938172514251)) = box17503_2_gram695_run8 := by decide +kernel

private def box17503_2_gram695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram695_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a12130321021a942969276a285))).map Grid.toRows)
private def box17503_2_gram695_run16 : Option (Grid 11) := box17503_2_gram695_run16Rows.map Grid.ofRows
private theorem box17503_2_gram695_run16_eq : (box17503_2_gram695_run8.bind (run row17503Orientation.signs 8 0x9183934292a142a12130321021a942969276a285)) = box17503_2_gram695_run16 := by decide +kernel

private def box17503_2_gram695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram695_run16.bind (run row17503Orientation.signs 2 0x91839342))).map Grid.toRows)
private def box17503_2_gram695_run24 : Option (Grid 11) := box17503_2_gram695_run24Rows.map Grid.ofRows
private theorem box17503_2_gram695_run24_eq : (box17503_2_gram695_run16.bind (run row17503Orientation.signs 2 0x91839342)) = box17503_2_gram695_run24 := by decide +kernel

private theorem box17503_2_gram695_run : box17503_2_gram693_right.bind (run row17503Orientation.signs 26 0x9183934292a142a12130321021a942969276a2859285a974954354a1978193817251425182a053a851a8a087918487a184a1a081) = box17503_2_gram695_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x9183934292a142a12130321021a942969276a2859285a974954354a1978193817251425182a053a851a8a087918487a184a1a081 box17503_2_gram695_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x9183934292a142a12130321021a942969276a2859285a974954354a19781938172514251 box17503_2_gram695_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x9183934292a142a12130321021a942969276a285 box17503_2_gram695_run16_eq (box17503_2_gram695_run24_eq)))

def box17503_2_gram695 : Tree 11 := .close 26 0x9183934292a142a12130321021a942969276a2859285a974954354a1978193817251425182a053a851a8a087918487a184a1a081
private theorem box17503_2_gram695_checked : box17503_2_gram695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram693_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram695_run (by decide +kernel)

def box17503_2_gram693 : Tree 11 := .split 23 0x9183a9749381a25164a7518797a475a174a1a371873171a4918387a19381745187a575a154a1438151a851a484a1 8 10 (-79303983267753) box17503_2_gram694 box17503_2_gram695
private theorem box17503_2_gram693_checked : box17503_2_gram693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram691_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram693_run box17503_2_gram693_left_eq box17503_2_gram693_right_eq box17503_2_gram694_checked box17503_2_gram695_checked

def box17503_2_gram691 : Tree 11 := .split 3 0xa083a3818031 1 10 (105126949014548) box17503_2_gram692 box17503_2_gram693
private theorem box17503_2_gram691_checked : box17503_2_gram691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram690_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram691_run box17503_2_gram691_left_eq box17503_2_gram691_right_eq box17503_2_gram692_checked box17503_2_gram693_checked

private def box17503_2_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram690_right.bind (run row17503Orientation.signs 2 0x84318031))).map Grid.toRows)
private def box17503_2_gram696_run0 : Option (Grid 11) := box17503_2_gram696_run0Rows.map Grid.ofRows
private theorem box17503_2_gram696_run0_eq : (box17503_2_gram690_right.bind (run row17503Orientation.signs 2 0x84318031)) = box17503_2_gram696_run0 := by decide +kernel

private theorem box17503_2_gram696_run : box17503_2_gram690_right.bind (run row17503Orientation.signs 2 0x84318031) = box17503_2_gram696_run0 :=
  box17503_2_gram696_run0_eq

private def box17503_2_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram696_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram696_left : Option (Grid 11) := box17503_2_gram696_leftRows.map Grid.ofRows
private theorem box17503_2_gram696_left_eq : splitChild? row17503Orientation.signs box17503_2_gram696_run0 0 0 1 10 (105126949014548) false = box17503_2_gram696_left := by decide +kernel

private def box17503_2_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram696_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram696_right : Option (Grid 11) := box17503_2_gram696_rightRows.map Grid.ofRows
private theorem box17503_2_gram696_right_eq : splitChild? row17503Orientation.signs box17503_2_gram696_run0 0 0 1 10 (105126949014548) true = box17503_2_gram696_right := by decide +kernel

private def box17503_2_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram696_left.bind (run row17503Orientation.signs 3 0x54a1438151a8))).map Grid.toRows)
private def box17503_2_gram697_run0 : Option (Grid 11) := box17503_2_gram697_run0Rows.map Grid.ofRows
private theorem box17503_2_gram697_run0_eq : (box17503_2_gram696_left.bind (run row17503Orientation.signs 3 0x54a1438151a8)) = box17503_2_gram697_run0 := by decide +kernel

private theorem box17503_2_gram697_run : box17503_2_gram696_left.bind (run row17503Orientation.signs 3 0x54a1438151a8) = box17503_2_gram697_run0 :=
  box17503_2_gram697_run0_eq

private def box17503_2_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram697_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram697_left : Option (Grid 11) := box17503_2_gram697_leftRows.map Grid.ofRows
private theorem box17503_2_gram697_left_eq : splitChild? row17503Orientation.signs box17503_2_gram697_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram697_left := by decide +kernel

private def box17503_2_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram697_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram697_right : Option (Grid 11) := box17503_2_gram697_rightRows.map Grid.ofRows
private theorem box17503_2_gram697_right_eq : splitChild? row17503Orientation.signs box17503_2_gram697_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram697_right := by decide +kernel

private def box17503_2_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram697_left.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a575a154a19381438191a851a884a1a081))).map Grid.toRows)
private def box17503_2_gram698_run0 : Option (Grid 11) := box17503_2_gram698_run0Rows.map Grid.ofRows
private theorem box17503_2_gram698_run0_eq : (box17503_2_gram697_left.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a575a154a19381438191a851a884a1a081)) = box17503_2_gram698_run0 := by decide +kernel

private def box17503_2_gram698_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run0.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a5))).map Grid.toRows)
private def box17503_2_gram698_run8 : Option (Grid 11) := box17503_2_gram698_run8Rows.map Grid.ofRows
private theorem box17503_2_gram698_run8_eq : (box17503_2_gram698_run0.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a5)) = box17503_2_gram698_run8 := by decide +kernel

private def box17503_2_gram698_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run8.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083))).map Grid.toRows)
private def box17503_2_gram698_run16 : Option (Grid 11) := box17503_2_gram698_run16Rows.map Grid.ofRows
private theorem box17503_2_gram698_run16_eq : (box17503_2_gram698_run8.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083)) = box17503_2_gram698_run16 := by decide +kernel

private def box17503_2_gram698_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run16.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1))).map Grid.toRows)
private def box17503_2_gram698_run24 : Option (Grid 11) := box17503_2_gram698_run24Rows.map Grid.ofRows
private theorem box17503_2_gram698_run24_eq : (box17503_2_gram698_run16.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1)) = box17503_2_gram698_run24 := by decide +kernel

private def box17503_2_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run24.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276))).map Grid.toRows)
private def box17503_2_gram698_run32 : Option (Grid 11) := box17503_2_gram698_run32Rows.map Grid.ofRows
private theorem box17503_2_gram698_run32_eq : (box17503_2_gram698_run24.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276)) = box17503_2_gram698_run32 := by decide +kernel

private def box17503_2_gram698_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run32.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a285))).map Grid.toRows)
private def box17503_2_gram698_run40 : Option (Grid 11) := box17503_2_gram698_run40Rows.map Grid.ofRows
private theorem box17503_2_gram698_run40_eq : (box17503_2_gram698_run32.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a285)) = box17503_2_gram698_run40 := by decide +kernel

private def box17503_2_gram698_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run40.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041))).map Grid.toRows)
private def box17503_2_gram698_run48 : Option (Grid 11) := box17503_2_gram698_run48Rows.map Grid.ofRows
private theorem box17503_2_gram698_run48_eq : (box17503_2_gram698_run40.bind (run row17503Orientation.signs 8 0x409290524052954254a192a142a14051a9419041)) = box17503_2_gram698_run48 := by decide +kernel

private def box17503_2_gram698_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram698_run48.bind (run row17503Orientation.signs 2 0x40929052))).map Grid.toRows)
private def box17503_2_gram698_run56 : Option (Grid 11) := box17503_2_gram698_run56Rows.map Grid.ofRows
private theorem box17503_2_gram698_run56_eq : (box17503_2_gram698_run48.bind (run row17503Orientation.signs 2 0x40929052)) = box17503_2_gram698_run56 := by decide +kernel

private theorem box17503_2_gram698_run : box17503_2_gram697_left.bind (run row17503Orientation.signs 58 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a575a154a19381438191a851a884a1a081) = box17503_2_gram698_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a575a154a19381438191a851a884a1a081 box17503_2_gram698_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a5 box17503_2_gram698_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083 box17503_2_gram698_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1 box17503_2_gram698_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276 box17503_2_gram698_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a285 box17503_2_gram698_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x409290524052954254a192a142a14051a9419041 box17503_2_gram698_run48_eq (box17503_2_gram698_run56_eq)))))))

def box17503_2_gram698 : Tree 11 := .close 58 0x409290524052954254a192a142a14051a9419041502121a0512021a9409842969276a28591a2905292a17251425182a021a09276a2857251904182a050a85187a97440a1a071a251703175a864a7518797a47083954374a1873153a871a487a1745187a575a154a19381438191a851a884a1a081
private theorem box17503_2_gram698_checked : box17503_2_gram698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram697_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram698_run (by decide +kernel)

private def box17503_2_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram697_right.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a475a174a17451a25175a851a887a3a381))).map Grid.toRows)
private def box17503_2_gram699_run0 : Option (Grid 11) := box17503_2_gram699_run0Rows.map Grid.ofRows
private theorem box17503_2_gram699_run0_eq : (box17503_2_gram697_right.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a475a174a17451a25175a851a887a3a381)) = box17503_2_gram699_run0 := by decide +kernel

private def box17503_2_gram699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram699_run0.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a4))).map Grid.toRows)
private def box17503_2_gram699_run8 : Option (Grid 11) := box17503_2_gram699_run8Rows.map Grid.ofRows
private theorem box17503_2_gram699_run8_eq : (box17503_2_gram699_run0.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a4)) = box17503_2_gram699_run8 := by decide +kernel

private def box17503_2_gram699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram699_run8.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a0717251))).map Grid.toRows)
private def box17503_2_gram699_run16 : Option (Grid 11) := box17503_2_gram699_run16Rows.map Grid.ofRows
private theorem box17503_2_gram699_run16_eq : (box17503_2_gram699_run8.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a0717251)) = box17503_2_gram699_run16 := by decide +kernel

private def box17503_2_gram699_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram699_run16.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a272514251))).map Grid.toRows)
private def box17503_2_gram699_run24 : Option (Grid 11) := box17503_2_gram699_run24Rows.map Grid.ofRows
private theorem box17503_2_gram699_run24_eq : (box17503_2_gram699_run16.bind (run row17503Orientation.signs 8 0x9183934242a1938121a0321021a942969276a28591a272514251)) = box17503_2_gram699_run24 := by decide +kernel

private def box17503_2_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram699_run24.bind (run row17503Orientation.signs 5 0x9183934242a1938121a0))).map Grid.toRows)
private def box17503_2_gram699_run32 : Option (Grid 11) := box17503_2_gram699_run32Rows.map Grid.ofRows
private theorem box17503_2_gram699_run32_eq : (box17503_2_gram699_run24.bind (run row17503Orientation.signs 5 0x9183934242a1938121a0)) = box17503_2_gram699_run32 := by decide +kernel

private theorem box17503_2_gram699_run : box17503_2_gram697_right.bind (run row17503Orientation.signs 37 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a475a174a17451a25175a851a887a3a381) = box17503_2_gram699_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a475a174a17451a25175a851a887a3a381 box17503_2_gram699_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a4 box17503_2_gram699_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a0717251 box17503_2_gram699_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x9183934242a1938121a0321021a942969276a28591a272514251 box17503_2_gram699_run24_eq (box17503_2_gram699_run32_eq))))

def box17503_2_gram699 : Tree 11 := .close 37 0x9183934242a1938121a0321021a942969276a28591a27251425182a021a0a28582a09276a974a07172517031a08797a4708374a1873187a571a475a174a17451a25175a851a887a3a381
private theorem box17503_2_gram699_checked : box17503_2_gram699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram697_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram699_run (by decide +kernel)

def box17503_2_gram697 : Tree 11 := .split 3 0x54a1438151a8 8 10 (-79303983267753) box17503_2_gram698 box17503_2_gram699
private theorem box17503_2_gram697_checked : box17503_2_gram697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram696_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram697_run box17503_2_gram697_left_eq box17503_2_gram697_right_eq box17503_2_gram698_checked box17503_2_gram699_checked

private def box17503_2_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram696_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_2_gram700_run0 : Option (Grid 11) := box17503_2_gram700_run0Rows.map Grid.ofRows
private theorem box17503_2_gram700_run0_eq : (box17503_2_gram696_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_2_gram700_run0 := by decide +kernel

private theorem box17503_2_gram700_run : box17503_2_gram696_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_2_gram700_run0 :=
  box17503_2_gram700_run0_eq

private def box17503_2_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram700_run0 0 0 8 10 (-79303983267753) false).map Grid.toRows)
private def box17503_2_gram700_left : Option (Grid 11) := box17503_2_gram700_leftRows.map Grid.ofRows
private theorem box17503_2_gram700_left_eq : splitChild? row17503Orientation.signs box17503_2_gram700_run0 0 0 8 10 (-79303983267753) false = box17503_2_gram700_left := by decide +kernel

private def box17503_2_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram700_run0 0 0 8 10 (-79303983267753) true).map Grid.toRows)
private def box17503_2_gram700_right : Option (Grid 11) := box17503_2_gram700_rightRows.map Grid.ofRows
private theorem box17503_2_gram700_right_eq : splitChild? row17503Orientation.signs box17503_2_gram700_run0 0 0 8 10 (-79303983267753) true = box17503_2_gram700_right := by decide +kernel

private def box17503_2_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram700_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745175a154a175a891a851a884a1))).map Grid.toRows)
private def box17503_2_gram701_run0 : Option (Grid 11) := box17503_2_gram701_run0Rows.map Grid.ofRows
private theorem box17503_2_gram701_run0_eq : (box17503_2_gram700_left.bind (run row17503Orientation.signs 8 0x53a874a1a37171a4745175a154a175a891a851a884a1)) = box17503_2_gram701_run0 := by decide +kernel

private def box17503_2_gram701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram701_run0.bind (run row17503Orientation.signs 3 0x53a874a1a371))).map Grid.toRows)
private def box17503_2_gram701_run8 : Option (Grid 11) := box17503_2_gram701_run8Rows.map Grid.ofRows
private theorem box17503_2_gram701_run8_eq : (box17503_2_gram701_run0.bind (run row17503Orientation.signs 3 0x53a874a1a371)) = box17503_2_gram701_run8 := by decide +kernel

private theorem box17503_2_gram701_run : box17503_2_gram700_left.bind (run row17503Orientation.signs 11 0x53a874a1a37171a4745175a154a175a891a851a884a1) = box17503_2_gram701_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x53a874a1a37171a4745175a154a175a891a851a884a1 box17503_2_gram701_run0_eq (box17503_2_gram701_run8_eq)

private def box17503_2_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram701_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram701_left : Option (Grid 11) := box17503_2_gram701_leftRows.map Grid.ofRows
private theorem box17503_2_gram701_left_eq : splitChild? row17503Orientation.signs box17503_2_gram701_run8 0 0 1 8 (183019345433864) false = box17503_2_gram701_left := by decide +kernel

private def box17503_2_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram701_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram701_right : Option (Grid 11) := box17503_2_gram701_rightRows.map Grid.ofRows
private theorem box17503_2_gram701_right_eq : splitChild? row17503Orientation.signs box17503_2_gram701_run8 0 0 1 8 (183019345433864) true = box17503_2_gram701_right := by decide +kernel

private def box17503_2_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram701_left.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a98587a3954384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram702_run0 : Option (Grid 11) := box17503_2_gram702_run0Rows.map Grid.ofRows
private theorem box17503_2_gram702_run0_eq : (box17503_2_gram701_left.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a98587a3954384a1a38193814381a0818031)) = box17503_2_gram702_run0 := by decide +kernel

private def box17503_2_gram702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram702_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a985))).map Grid.toRows)
private def box17503_2_gram702_run8 : Option (Grid 11) := box17503_2_gram702_run8Rows.map Grid.ofRows
private theorem box17503_2_gram702_run8_eq : (box17503_2_gram702_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a985)) = box17503_2_gram702_run8 := by decide +kernel

private def box17503_2_gram702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram702_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4a943954354a192a193814381a251))).map Grid.toRows)
private def box17503_2_gram702_run16 : Option (Grid 11) := box17503_2_gram702_run16Rows.map Grid.ofRows
private theorem box17503_2_gram702_run16_eq : (box17503_2_gram702_run8.bind (run row17503Orientation.signs 8 0xa21021a99276a98597a491a4a943954354a192a193814381a251)) = box17503_2_gram702_run16 := by decide +kernel

private def box17503_2_gram702_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram702_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a98597a4))).map Grid.toRows)
private def box17503_2_gram702_run24 : Option (Grid 11) := box17503_2_gram702_run24Rows.map Grid.ofRows
private theorem box17503_2_gram702_run24_eq : (box17503_2_gram702_run16.bind (run row17503Orientation.signs 5 0xa21021a99276a98597a4)) = box17503_2_gram702_run24 := by decide +kernel

private theorem box17503_2_gram702_run : box17503_2_gram701_left.bind (run row17503Orientation.signs 29 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a98587a3954384a1a38193814381a0818031) = box17503_2_gram702_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a98587a3954384a1a38193814381a0818031 box17503_2_gram702_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a985 box17503_2_gram702_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa21021a99276a98597a491a4a943954354a192a193814381a251 box17503_2_gram702_run16_eq (box17503_2_gram702_run24_eq)))

def box17503_2_gram702 : Tree 11 := .close 29 0xa21021a99276a98597a491a4a943954354a192a193814381a2517251a941215075a891a851a850a8a98587a3954384a1a38193814381a0818031
private theorem box17503_2_gram702_checked : box17503_2_gram702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram701_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram702_run (by decide +kernel)

private def box17503_2_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram701_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a47251a94191a8a985954375a154a193814381a25151a8a381))).map Grid.toRows)
private def box17503_2_gram703_run0 : Option (Grid 11) := box17503_2_gram703_run0Rows.map Grid.ofRows
private theorem box17503_2_gram703_run0_eq : (box17503_2_gram701_right.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a47251a94191a8a985954375a154a193814381a25151a8a381)) = box17503_2_gram703_run0 := by decide +kernel

private def box17503_2_gram703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram703_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a47251a94191a8a985))).map Grid.toRows)
private def box17503_2_gram703_run8 : Option (Grid 11) := box17503_2_gram703_run8Rows.map Grid.ofRows
private theorem box17503_2_gram703_run8_eq : (box17503_2_gram703_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8927697a491a47251a94191a8a985)) = box17503_2_gram703_run8 := by decide +kernel

private def box17503_2_gram703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram703_run8.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_2_gram703_run16 : Option (Grid 11) := box17503_2_gram703_run16Rows.map Grid.ofRows
private theorem box17503_2_gram703_run16_eq : (box17503_2_gram703_run8.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_2_gram703_run16 := by decide +kernel

private theorem box17503_2_gram703_run : box17503_2_gram701_right.bind (run row17503Orientation.signs 19 0x321032a921a993a8927697a491a47251a94191a8a985954375a154a193814381a25151a8a381) = box17503_2_gram703_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x321032a921a993a8927697a491a47251a94191a8a985954375a154a193814381a25151a8a381 box17503_2_gram703_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a8927697a491a47251a94191a8a985 box17503_2_gram703_run8_eq (box17503_2_gram703_run16_eq))

def box17503_2_gram703 : Tree 11 := .close 19 0x321032a921a993a8927697a491a47251a94191a8a985954375a154a193814381a25151a8a381
private theorem box17503_2_gram703_checked : box17503_2_gram703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram701_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram703_run (by decide +kernel)

def box17503_2_gram701 : Tree 11 := .split 11 0x53a874a1a37171a4745175a154a175a891a851a884a1 1 8 (183019345433864) box17503_2_gram702 box17503_2_gram703
private theorem box17503_2_gram701_checked : box17503_2_gram701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram700_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram701_run box17503_2_gram701_left_eq box17503_2_gram701_right_eq box17503_2_gram702_checked box17503_2_gram703_checked

private def box17503_2_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram700_right.bind (run row17503Orientation.signs 8 0x53a864a787a174a1a37171a47451725187a575a154a1a25191a851a884a1))).map Grid.toRows)
private def box17503_2_gram704_run0 : Option (Grid 11) := box17503_2_gram704_run0Rows.map Grid.ofRows
private theorem box17503_2_gram704_run0_eq : (box17503_2_gram700_right.bind (run row17503Orientation.signs 8 0x53a864a787a174a1a37171a47451725187a575a154a1a25191a851a884a1)) = box17503_2_gram704_run0 := by decide +kernel

private def box17503_2_gram704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram704_run0.bind (run row17503Orientation.signs 7 0x53a864a787a174a1a37171a47451))).map Grid.toRows)
private def box17503_2_gram704_run8 : Option (Grid 11) := box17503_2_gram704_run8Rows.map Grid.ofRows
private theorem box17503_2_gram704_run8_eq : (box17503_2_gram704_run0.bind (run row17503Orientation.signs 7 0x53a864a787a174a1a37171a47451)) = box17503_2_gram704_run8 := by decide +kernel

private theorem box17503_2_gram704_run : box17503_2_gram700_right.bind (run row17503Orientation.signs 15 0x53a864a787a174a1a37171a47451725187a575a154a1a25191a851a884a1) = box17503_2_gram704_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x53a864a787a174a1a37171a47451725187a575a154a1a25191a851a884a1 box17503_2_gram704_run0_eq (box17503_2_gram704_run8_eq)

private def box17503_2_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram704_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram704_left : Option (Grid 11) := box17503_2_gram704_leftRows.map Grid.ofRows
private theorem box17503_2_gram704_left_eq : splitChild? row17503Orientation.signs box17503_2_gram704_run8 0 0 1 8 (183019345433864) false = box17503_2_gram704_left := by decide +kernel

private def box17503_2_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram704_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram704_right : Option (Grid 11) := box17503_2_gram704_rightRows.map Grid.ofRows
private theorem box17503_2_gram704_right_eq : splitChild? row17503Orientation.signs box17503_2_gram704_run8 0 0 1 8 (183019345433864) true = box17503_2_gram704_right := by decide +kernel

private def box17503_2_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram704_left.bind (run row17503Orientation.signs 8 0x8094906260526571903175a850a892766194918484a140a197819381a08187318031))).map Grid.toRows)
private def box17503_2_gram705_run0 : Option (Grid 11) := box17503_2_gram705_run0Rows.map Grid.ofRows
private theorem box17503_2_gram705_run0_eq : (box17503_2_gram704_left.bind (run row17503Orientation.signs 8 0x8094906260526571903175a850a892766194918484a140a197819381a08187318031)) = box17503_2_gram705_run0 := by decide +kernel

private def box17503_2_gram705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram705_run0.bind (run row17503Orientation.signs 8 0x8094906260526571903175a850a892766194))).map Grid.toRows)
private def box17503_2_gram705_run8 : Option (Grid 11) := box17503_2_gram705_run8Rows.map Grid.ofRows
private theorem box17503_2_gram705_run8_eq : (box17503_2_gram705_run0.bind (run row17503Orientation.signs 8 0x8094906260526571903175a850a892766194)) = box17503_2_gram705_run8 := by decide +kernel

private def box17503_2_gram705_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram705_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_2_gram705_run16 : Option (Grid 11) := box17503_2_gram705_run16Rows.map Grid.ofRows
private theorem box17503_2_gram705_run16_eq : (box17503_2_gram705_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_2_gram705_run16 := by decide +kernel

private theorem box17503_2_gram705_run : box17503_2_gram704_left.bind (run row17503Orientation.signs 17 0x8094906260526571903175a850a892766194918484a140a197819381a08187318031) = box17503_2_gram705_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8094906260526571903175a850a892766194918484a140a197819381a08187318031 box17503_2_gram705_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8094906260526571903175a850a892766194 box17503_2_gram705_run8_eq (box17503_2_gram705_run16_eq))

def box17503_2_gram705 : Tree 11 := .close 17 0x8094906260526571903175a850a892766194918484a140a197819381a08187318031
private theorem box17503_2_gram705_checked : box17503_2_gram705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram704_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram705_run (by decide +kernel)

private def box17503_2_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram704_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a47251a94182a021a091a851a8a9859543a38193814381a0818031))).map Grid.toRows)
private def box17503_2_gram706_run0 : Option (Grid 11) := box17503_2_gram706_run0Rows.map Grid.ofRows
private theorem box17503_2_gram706_run0_eq : (box17503_2_gram704_right.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a47251a94182a021a091a851a8a9859543a38193814381a0818031)) = box17503_2_gram706_run0 := by decide +kernel

private def box17503_2_gram706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram706_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a47251a94182a021a091a8))).map Grid.toRows)
private def box17503_2_gram706_run8 : Option (Grid 11) := box17503_2_gram706_run8Rows.map Grid.ofRows
private theorem box17503_2_gram706_run8_eq : (box17503_2_gram706_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a28597a47251a94182a021a091a8)) = box17503_2_gram706_run8 := by decide +kernel

private def box17503_2_gram706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram706_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8))).map Grid.toRows)
private def box17503_2_gram706_run16 : Option (Grid 11) := box17503_2_gram706_run16Rows.map Grid.ofRows
private theorem box17503_2_gram706_run16_eq : (box17503_2_gram706_run8.bind (run row17503Orientation.signs 4 0x321032a921a993a8)) = box17503_2_gram706_run16 := by decide +kernel

private theorem box17503_2_gram706_run : box17503_2_gram704_right.bind (run row17503Orientation.signs 20 0x321032a921a993a89276a28597a47251a94182a021a091a851a8a9859543a38193814381a0818031) = box17503_2_gram706_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321032a921a993a89276a28597a47251a94182a021a091a851a8a9859543a38193814381a0818031 box17503_2_gram706_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a993a89276a28597a47251a94182a021a091a8 box17503_2_gram706_run8_eq (box17503_2_gram706_run16_eq))

def box17503_2_gram706 : Tree 11 := .close 20 0x321032a921a993a89276a28597a47251a94182a021a091a851a8a9859543a38193814381a0818031
private theorem box17503_2_gram706_checked : box17503_2_gram706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram704_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram706_run (by decide +kernel)

def box17503_2_gram704 : Tree 11 := .split 15 0x53a864a787a174a1a37171a47451725187a575a154a1a25191a851a884a1 1 8 (183019345433864) box17503_2_gram705 box17503_2_gram706
private theorem box17503_2_gram704_checked : box17503_2_gram704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram700_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram704_run box17503_2_gram704_left_eq box17503_2_gram704_right_eq box17503_2_gram705_checked box17503_2_gram706_checked

def box17503_2_gram700 : Tree 11 := .split 2 0x91a451a4 8 10 (-79303983267753) box17503_2_gram701 box17503_2_gram704
private theorem box17503_2_gram700_checked : box17503_2_gram700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram696_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram700_run box17503_2_gram700_left_eq box17503_2_gram700_right_eq box17503_2_gram701_checked box17503_2_gram704_checked

def box17503_2_gram696 : Tree 11 := .split 2 0x84318031 1 10 (105126949014548) box17503_2_gram697 box17503_2_gram700
private theorem box17503_2_gram696_checked : box17503_2_gram696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram690_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram696_run box17503_2_gram696_left_eq box17503_2_gram696_right_eq box17503_2_gram697_checked box17503_2_gram700_checked

def box17503_2_gram690 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram691 box17503_2_gram696
private theorem box17503_2_gram690_checked : box17503_2_gram690.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram689_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram690_run box17503_2_gram690_left_eq box17503_2_gram690_right_eq box17503_2_gram691_checked box17503_2_gram696_checked

private theorem box17503_2_gram707_run : box17503_2_gram689_right.bind (run row17503Orientation.signs 0 0x0) = box17503_2_gram689_right :=
  run_from_zero row17503Orientation.signs 0 box17503_2_gram689_right

private def box17503_2_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram689_right 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram707_left : Option (Grid 11) := box17503_2_gram707_leftRows.map Grid.ofRows
private theorem box17503_2_gram707_left_eq : splitChild? row17503Orientation.signs box17503_2_gram689_right 0 0 1 8 (170531361739392) false = box17503_2_gram707_left := by decide +kernel

private def box17503_2_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram689_right 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram707_right : Option (Grid 11) := box17503_2_gram707_rightRows.map Grid.ofRows
private theorem box17503_2_gram707_right_eq : splitChild? row17503Orientation.signs box17503_2_gram689_right 0 0 1 8 (170531361739392) true = box17503_2_gram707_right := by decide +kernel

private def box17503_2_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram707_left.bind (run row17503Orientation.signs 8 0x918393819183a081408140319184a08384a1a38143818031))).map Grid.toRows)
private def box17503_2_gram708_run0 : Option (Grid 11) := box17503_2_gram708_run0Rows.map Grid.ofRows
private theorem box17503_2_gram708_run0_eq : (box17503_2_gram707_left.bind (run row17503Orientation.signs 8 0x918393819183a081408140319184a08384a1a38143818031)) = box17503_2_gram708_run0 := by decide +kernel

private def box17503_2_gram708_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram708_run0.bind (run row17503Orientation.signs 4 0x918393819183a081))).map Grid.toRows)
private def box17503_2_gram708_run8 : Option (Grid 11) := box17503_2_gram708_run8Rows.map Grid.ofRows
private theorem box17503_2_gram708_run8_eq : (box17503_2_gram708_run0.bind (run row17503Orientation.signs 4 0x918393819183a081)) = box17503_2_gram708_run8 := by decide +kernel

private theorem box17503_2_gram708_run : box17503_2_gram707_left.bind (run row17503Orientation.signs 12 0x918393819183a081408140319184a08384a1a38143818031) = box17503_2_gram708_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x918393819183a081408140319184a08384a1a38143818031 box17503_2_gram708_run0_eq (box17503_2_gram708_run8_eq)

private def box17503_2_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram708_run8 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram708_left : Option (Grid 11) := box17503_2_gram708_leftRows.map Grid.ofRows
private theorem box17503_2_gram708_left_eq : splitChild? row17503Orientation.signs box17503_2_gram708_run8 0 0 8 10 (-53481017520957) false = box17503_2_gram708_left := by decide +kernel

private def box17503_2_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram708_run8 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram708_right : Option (Grid 11) := box17503_2_gram708_rightRows.map Grid.ofRows
private theorem box17503_2_gram708_right_eq : splitChild? row17503Orientation.signs box17503_2_gram708_run8 0 0 8 10 (-53481017520957) true = box17503_2_gram708_right := by decide +kernel

private def box17503_2_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram708_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745184a082a075a8a08787a154a1a25151a887a3a381))).map Grid.toRows)
private def box17503_2_gram709_run0 : Option (Grid 11) := box17503_2_gram709_run0Rows.map Grid.ofRows
private theorem box17503_2_gram709_run0_eq : (box17503_2_gram708_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745184a082a075a8a08787a154a1a25151a887a3a381)) = box17503_2_gram709_run0 := by decide +kernel

private def box17503_2_gram709_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram709_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745184a082a0))).map Grid.toRows)
private def box17503_2_gram709_run8 : Option (Grid 11) := box17503_2_gram709_run8Rows.map Grid.ofRows
private theorem box17503_2_gram709_run8_eq : (box17503_2_gram709_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184a97474a19781745184a082a0)) = box17503_2_gram709_run8 := by decide +kernel

private def box17503_2_gram709_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram709_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_2_gram709_run16 : Option (Grid 11) := box17503_2_gram709_run16Rows.map Grid.ofRows
private theorem box17503_2_gram709_run16_eq : (box17503_2_gram709_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_2_gram709_run16 := by decide +kernel

private theorem box17503_2_gram709_run : box17503_2_gram708_left.bind (run row17503Orientation.signs 20 0xa21021a99276a28572859184a97474a19781745184a082a075a8a08787a154a1a25151a887a3a381) = box17503_2_gram709_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a28572859184a97474a19781745184a082a075a8a08787a154a1a25151a887a3a381 box17503_2_gram709_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a28572859184a97474a19781745184a082a0 box17503_2_gram709_run8_eq (box17503_2_gram709_run16_eq))

def box17503_2_gram709 : Tree 11 := .close 20 0xa21021a99276a28572859184a97474a19781745184a082a075a8a08787a154a1a25151a887a3a381
private theorem box17503_2_gram709_checked : box17503_2_gram709.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram708_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram709_run (by decide +kernel)

private def box17503_2_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram708_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a14081a25151a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_2_gram710_run0 : Option (Grid 11) := box17503_2_gram710_run0Rows.map Grid.ofRows
private theorem box17503_2_gram710_run0_eq : (box17503_2_gram708_right.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a14081a25151a8918487a384a1a381a081)) = box17503_2_gram710_run0 := by decide +kernel

private def box17503_2_gram710_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram710_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a1))).map Grid.toRows)
private def box17503_2_gram710_run8 : Option (Grid 11) := box17503_2_gram710_run8Rows.map Grid.ofRows
private theorem box17503_2_gram710_run8_eq : (box17503_2_gram710_run0.bind (run row17503Orientation.signs 8 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a1)) = box17503_2_gram710_run8 := by decide +kernel

private def box17503_2_gram710_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram710_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97474a1))).map Grid.toRows)
private def box17503_2_gram710_run16 : Option (Grid 11) := box17503_2_gram710_run16Rows.map Grid.ofRows
private theorem box17503_2_gram710_run16_eq : (box17503_2_gram710_run8.bind (run row17503Orientation.signs 7 0x21a99276a28572859184a97474a1)) = box17503_2_gram710_run16 := by decide +kernel

private theorem box17503_2_gram710_run : box17503_2_gram708_right.bind (run row17503Orientation.signs 23 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a14081a25151a8918487a384a1a381a081) = box17503_2_gram710_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a14081a25151a8918487a384a1a381a081 box17503_2_gram710_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a1 box17503_2_gram710_run8_eq (box17503_2_gram710_run16_eq))

def box17503_2_gram710 : Tree 11 := .close 23 0x21a99276a28572859184a97474a1978184a082a021a0748075a8a08787a14081a25151a8918487a384a1a381a081
private theorem box17503_2_gram710_checked : box17503_2_gram710.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram708_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram710_run (by decide +kernel)

def box17503_2_gram708 : Tree 11 := .split 12 0x918393819183a081408140319184a08384a1a38143818031 8 10 (-53481017520957) box17503_2_gram709 box17503_2_gram710
private theorem box17503_2_gram708_checked : box17503_2_gram708.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram707_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram708_run box17503_2_gram708_left_eq box17503_2_gram708_right_eq box17503_2_gram709_checked box17503_2_gram710_checked

private def box17503_2_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram707_right.bind (run row17503Orientation.signs 7 0x9183938191839381918384318031))).map Grid.toRows)
private def box17503_2_gram711_run0 : Option (Grid 11) := box17503_2_gram711_run0Rows.map Grid.ofRows
private theorem box17503_2_gram711_run0_eq : (box17503_2_gram707_right.bind (run row17503Orientation.signs 7 0x9183938191839381918384318031)) = box17503_2_gram711_run0 := by decide +kernel

private theorem box17503_2_gram711_run : box17503_2_gram707_right.bind (run row17503Orientation.signs 7 0x9183938191839381918384318031) = box17503_2_gram711_run0 :=
  box17503_2_gram711_run0_eq

private def box17503_2_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram711_run0 0 0 8 10 (-53481017520957) false).map Grid.toRows)
private def box17503_2_gram711_left : Option (Grid 11) := box17503_2_gram711_leftRows.map Grid.ofRows
private theorem box17503_2_gram711_left_eq : splitChild? row17503Orientation.signs box17503_2_gram711_run0 0 0 8 10 (-53481017520957) false = box17503_2_gram711_left := by decide +kernel

private def box17503_2_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram711_run0 0 0 8 10 (-53481017520957) true).map Grid.toRows)
private def box17503_2_gram711_right : Option (Grid 11) := box17503_2_gram711_rightRows.map Grid.ofRows
private theorem box17503_2_gram711_right_eq : splitChild? row17503Orientation.signs box17503_2_gram711_run0 0 0 8 10 (-53481017520957) true = box17503_2_gram711_right := by decide +kernel

private def box17503_2_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram711_left.bind (run row17503Orientation.signs 1 0x51a8))).map Grid.toRows)
private def box17503_2_gram712_run0 : Option (Grid 11) := box17503_2_gram712_run0Rows.map Grid.ofRows
private theorem box17503_2_gram712_run0_eq : (box17503_2_gram711_left.bind (run row17503Orientation.signs 1 0x51a8)) = box17503_2_gram712_run0 := by decide +kernel

private theorem box17503_2_gram712_run : box17503_2_gram711_left.bind (run row17503Orientation.signs 1 0x51a8) = box17503_2_gram712_run0 :=
  box17503_2_gram712_run0_eq

private def box17503_2_gram712_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram712_run0 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram712_left : Option (Grid 11) := box17503_2_gram712_leftRows.map Grid.ofRows
private theorem box17503_2_gram712_left_eq : splitChild? row17503Orientation.signs box17503_2_gram712_run0 0 0 1 10 (105126949014548) false = box17503_2_gram712_left := by decide +kernel

private def box17503_2_gram712_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram712_run0 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram712_right : Option (Grid 11) := box17503_2_gram712_rightRows.map Grid.ofRows
private theorem box17503_2_gram712_right_eq : splitChild? row17503Orientation.signs box17503_2_gram712_run0 0 0 1 10 (105126949014548) true = box17503_2_gram712_right := by decide +kernel

private def box17503_2_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram712_left.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451a25151a8918487a3a08384a154a1a381))).map Grid.toRows)
private def box17503_2_gram713_run0 : Option (Grid 11) := box17503_2_gram713_run0Rows.map Grid.ofRows
private theorem box17503_2_gram713_run0_eq : (box17503_2_gram712_left.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451a25151a8918487a3a08384a154a1a381)) = box17503_2_gram713_run0 := by decide +kernel

private def box17503_2_gram713_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram713_run0.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451))).map Grid.toRows)
private def box17503_2_gram713_run8 : Option (Grid 11) := box17503_2_gram713_run8Rows.map Grid.ofRows
private theorem box17503_2_gram713_run8_eq : (box17503_2_gram713_run0.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451)) = box17503_2_gram713_run8 := by decide +kernel

private def box17503_2_gram713_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram713_run8.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a087))).map Grid.toRows)
private def box17503_2_gram713_run16 : Option (Grid 11) := box17503_2_gram713_run16Rows.map Grid.ofRows
private theorem box17503_2_gram713_run16_eq : (box17503_2_gram713_run8.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a087)) = box17503_2_gram713_run16 := by decide +kernel

private def box17503_2_gram713_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram713_run16.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276))).map Grid.toRows)
private def box17503_2_gram713_run24 : Option (Grid 11) := box17503_2_gram713_run24Rows.map Grid.ofRows
private theorem box17503_2_gram713_run24_eq : (box17503_2_gram713_run16.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276)) = box17503_2_gram713_run24 := by decide +kernel

private def box17503_2_gram713_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram713_run24.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285))).map Grid.toRows)
private def box17503_2_gram713_run32 : Option (Grid 11) := box17503_2_gram713_run32Rows.map Grid.ofRows
private theorem box17503_2_gram713_run32_eq : (box17503_2_gram713_run24.bind (run row17503Orientation.signs 8 0x92a1a251a941a92121a0512021a99276a285)) = box17503_2_gram713_run32 := by decide +kernel

private def box17503_2_gram713_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram713_run32.bind (run row17503Orientation.signs 1 0x92a1))).map Grid.toRows)
private def box17503_2_gram713_run40 : Option (Grid 11) := box17503_2_gram713_run40Rows.map Grid.ofRows
private theorem box17503_2_gram713_run40_eq : (box17503_2_gram713_run32.bind (run row17503Orientation.signs 1 0x92a1)) = box17503_2_gram713_run40 := by decide +kernel

private theorem box17503_2_gram713_run : box17503_2_gram712_left.bind (run row17503Orientation.signs 41 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451a25151a8918487a3a08384a154a1a381) = box17503_2_gram713_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451a25151a8918487a3a08384a154a1a381 box17503_2_gram713_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451 box17503_2_gram713_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a087 box17503_2_gram713_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276 box17503_2_gram713_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x92a1a251a941a92121a0512021a99276a285 box17503_2_gram713_run32_eq (box17503_2_gram713_run40_eq)))))

def box17503_2_gram713 : Tree 11 := .close 41 0x92a1a251a941a92121a0512021a99276a285a97491a2725182a021a050a8a0879276a28597a4a97474a17251703182a0a08797a471a4708387a175a174a1a0817451a25151a8918487a3a08384a154a1a381
private theorem box17503_2_gram713_checked : box17503_2_gram713.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram712_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram713_run (by decide +kernel)

private def box17503_2_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram712_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a25175a851a891a451a487a384a154a1a381))).map Grid.toRows)
private def box17503_2_gram714_run0 : Option (Grid 11) := box17503_2_gram714_run0Rows.map Grid.ofRows
private theorem box17503_2_gram714_run0_eq : (box17503_2_gram712_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a25175a851a891a451a487a384a154a1a381)) = box17503_2_gram714_run0 := by decide +kernel

private def box17503_2_gram714_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a251))).map Grid.toRows)
private def box17503_2_gram714_run8 : Option (Grid 11) := box17503_2_gram714_run8Rows.map Grid.ofRows
private theorem box17503_2_gram714_run8_eq : (box17503_2_gram714_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a251)) = box17503_2_gram714_run8 := by decide +kernel

private def box17503_2_gram714_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381))).map Grid.toRows)
private def box17503_2_gram714_run16 : Option (Grid 11) := box17503_2_gram714_run16Rows.map Grid.ofRows
private theorem box17503_2_gram714_run16_eq : (box17503_2_gram714_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381)) = box17503_2_gram714_run16 := by decide +kernel

private def box17503_2_gram714_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083))).map Grid.toRows)
private def box17503_2_gram714_run24 : Option (Grid 11) := box17503_2_gram714_run24Rows.map Grid.ofRows
private theorem box17503_2_gram714_run24_eq : (box17503_2_gram714_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083)) = box17503_2_gram714_run24 := by decide +kernel

private def box17503_2_gram714_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_2_gram714_run32 : Option (Grid 11) := box17503_2_gram714_run32Rows.map Grid.ofRows
private theorem box17503_2_gram714_run32_eq : (box17503_2_gram714_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_2_gram714_run32 := by decide +kernel

private def box17503_2_gram714_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_run32.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_2_gram714_run40 : Option (Grid 11) := box17503_2_gram714_run40Rows.map Grid.ofRows
private theorem box17503_2_gram714_run40_eq : (box17503_2_gram714_run32.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_2_gram714_run40 := by decide +kernel

private theorem box17503_2_gram714_run : box17503_2_gram712_right.bind (run row17503Orientation.signs 43 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a25175a851a891a451a487a384a154a1a381) = box17503_2_gram714_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a25175a851a891a451a487a384a154a1a381 box17503_2_gram714_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a251 box17503_2_gram714_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381 box17503_2_gram714_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083 box17503_2_gram714_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_2_gram714_run32_eq (box17503_2_gram714_run40_eq)))))

private def box17503_2_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram714_run40 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram714_left : Option (Grid 11) := box17503_2_gram714_leftRows.map Grid.ofRows
private theorem box17503_2_gram714_left_eq : splitChild? row17503Orientation.signs box17503_2_gram714_run40 0 0 1 8 (183019345433864) false = box17503_2_gram714_left := by decide +kernel

private def box17503_2_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram714_run40 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram714_right : Option (Grid 11) := box17503_2_gram714_rightRows.map Grid.ofRows
private theorem box17503_2_gram714_right_eq : splitChild? row17503Orientation.signs box17503_2_gram714_run40 0 0 1 8 (183019345433864) true = box17503_2_gram714_right := by decide +kernel

private def box17503_2_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a892769184a974918384a197819381a08172518731803121a0))).map Grid.toRows)
private def box17503_2_gram715_run0 : Option (Grid 11) := box17503_2_gram715_run0Rows.map Grid.ofRows
private theorem box17503_2_gram715_run0_eq : (box17503_2_gram714_left.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a892769184a974918384a197819381a08172518731803121a0)) = box17503_2_gram715_run0 := by decide +kernel

private def box17503_2_gram715_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram715_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a892769184a9749183))).map Grid.toRows)
private def box17503_2_gram715_run8 : Option (Grid 11) := box17503_2_gram715_run8Rows.map Grid.ofRows
private theorem box17503_2_gram715_run8_eq : (box17503_2_gram715_run0.bind (run row17503Orientation.signs 8 0xa291a251a94121a0512021a950a892769184a9749183)) = box17503_2_gram715_run8 := by decide +kernel

private def box17503_2_gram715_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram715_run8.bind (run row17503Orientation.signs 3 0xa291a251a941))).map Grid.toRows)
private def box17503_2_gram715_run16 : Option (Grid 11) := box17503_2_gram715_run16Rows.map Grid.ofRows
private theorem box17503_2_gram715_run16_eq : (box17503_2_gram715_run8.bind (run row17503Orientation.signs 3 0xa291a251a941)) = box17503_2_gram715_run16 := by decide +kernel

private theorem box17503_2_gram715_run : box17503_2_gram714_left.bind (run row17503Orientation.signs 19 0xa291a251a94121a0512021a950a892769184a974918384a197819381a08172518731803121a0) = box17503_2_gram715_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0xa291a251a94121a0512021a950a892769184a974918384a197819381a08172518731803121a0 box17503_2_gram715_run0_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a251a94121a0512021a950a892769184a9749183 box17503_2_gram715_run8_eq (box17503_2_gram715_run16_eq))

def box17503_2_gram715 : Tree 11 := .close 19 0xa291a251a94121a0512021a950a892769184a974918384a197819381a08172518731803121a0
private theorem box17503_2_gram715_checked : box17503_2_gram715.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram714_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram715_run (by decide +kernel)

private def box17503_2_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram714_right.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a8429692769285619491849183954384a193814381a08172518731803121a0))).map Grid.toRows)
private def box17503_2_gram716_run0 : Option (Grid 11) := box17503_2_gram716_run0Rows.map Grid.ofRows
private theorem box17503_2_gram716_run0_eq : (box17503_2_gram714_right.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a8429692769285619491849183954384a193814381a08172518731803121a0)) = box17503_2_gram716_run0 := by decide +kernel

private def box17503_2_gram716_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram716_run0.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a84296927692856194918491839543))).map Grid.toRows)
private def box17503_2_gram716_run8 : Option (Grid 11) := box17503_2_gram716_run8Rows.map Grid.ofRows
private theorem box17503_2_gram716_run8_eq : (box17503_2_gram716_run0.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a84296927692856194918491839543)) = box17503_2_gram716_run8 := by decide +kernel

private def box17503_2_gram716_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram716_run8.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a8))).map Grid.toRows)
private def box17503_2_gram716_run16 : Option (Grid 11) := box17503_2_gram716_run16Rows.map Grid.ofRows
private theorem box17503_2_gram716_run16_eq : (box17503_2_gram716_run8.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a8)) = box17503_2_gram716_run16 := by decide +kernel

private def box17503_2_gram716_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram716_run16.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a1))).map Grid.toRows)
private def box17503_2_gram716_run24 : Option (Grid 11) := box17503_2_gram716_run24Rows.map Grid.ofRows
private theorem box17503_2_gram716_run24_eq : (box17503_2_gram716_run16.bind (run row17503Orientation.signs 8 0x60949084645290526052504254a192a142a1)) = box17503_2_gram716_run24 := by decide +kernel

private def box17503_2_gram716_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram716_run24.bind (run row17503Orientation.signs 1 0x6094))).map Grid.toRows)
private def box17503_2_gram716_run32 : Option (Grid 11) := box17503_2_gram716_run32Rows.map Grid.ofRows
private theorem box17503_2_gram716_run32_eq : (box17503_2_gram716_run24.bind (run row17503Orientation.signs 1 0x6094)) = box17503_2_gram716_run32 := by decide +kernel

private theorem box17503_2_gram716_run : box17503_2_gram714_right.bind (run row17503Orientation.signs 33 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a8429692769285619491849183954384a193814381a08172518731803121a0) = box17503_2_gram716_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a8429692769285619491849183954384a193814381a08172518731803121a0 box17503_2_gram716_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a84296927692856194918491839543 box17503_2_gram716_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a8 box17503_2_gram716_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x60949084645290526052504254a192a142a1 box17503_2_gram716_run24_eq (box17503_2_gram716_run32_eq))))

def box17503_2_gram716 : Tree 11 := .close 33 0x60949084645290526052504254a192a142a140a165714251a941903121a075a851a850a8429692769285619491849183954384a193814381a08172518731803121a0
private theorem box17503_2_gram716_checked : box17503_2_gram716.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram714_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram716_run (by decide +kernel)

def box17503_2_gram714 : Tree 11 := .split 43 0xa28582a0a28582a0a28582a0a28582a0a28582a0a2859183938182a0a071703175a8a0877083873153a864a797a4918387a174a19381a37187a571a475a174a154a17451a25175a851a891a451a487a384a154a1a381 1 8 (183019345433864) box17503_2_gram715 box17503_2_gram716
private theorem box17503_2_gram714_checked : box17503_2_gram714.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram712_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram714_run box17503_2_gram714_left_eq box17503_2_gram714_right_eq box17503_2_gram715_checked box17503_2_gram716_checked

def box17503_2_gram712 : Tree 11 := .split 1 0x51a8 1 10 (105126949014548) box17503_2_gram713 box17503_2_gram714
private theorem box17503_2_gram712_checked : box17503_2_gram712.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram711_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram712_run box17503_2_gram712_left_eq box17503_2_gram712_right_eq box17503_2_gram713_checked box17503_2_gram714_checked

private def box17503_2_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram711_right.bind (run row17503Orientation.signs 8 0x75a8708387a1745187a575a154a151a89183a083a3819381))).map Grid.toRows)
private def box17503_2_gram717_run0 : Option (Grid 11) := box17503_2_gram717_run0Rows.map Grid.ofRows
private theorem box17503_2_gram717_run0_eq : (box17503_2_gram711_right.bind (run row17503Orientation.signs 8 0x75a8708387a1745187a575a154a151a89183a083a3819381)) = box17503_2_gram717_run0 := by decide +kernel

private def box17503_2_gram717_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram717_run0.bind (run row17503Orientation.signs 4 0x75a8708387a17451))).map Grid.toRows)
private def box17503_2_gram717_run8 : Option (Grid 11) := box17503_2_gram717_run8Rows.map Grid.ofRows
private theorem box17503_2_gram717_run8_eq : (box17503_2_gram717_run0.bind (run row17503Orientation.signs 4 0x75a8708387a17451)) = box17503_2_gram717_run8 := by decide +kernel

private theorem box17503_2_gram717_run : box17503_2_gram711_right.bind (run row17503Orientation.signs 12 0x75a8708387a1745187a575a154a151a89183a083a3819381) = box17503_2_gram717_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x75a8708387a1745187a575a154a151a89183a083a3819381 box17503_2_gram717_run0_eq (box17503_2_gram717_run8_eq)

private def box17503_2_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram717_run8 0 0 1 10 (105126949014548) false).map Grid.toRows)
private def box17503_2_gram717_left : Option (Grid 11) := box17503_2_gram717_leftRows.map Grid.ofRows
private theorem box17503_2_gram717_left_eq : splitChild? row17503Orientation.signs box17503_2_gram717_run8 0 0 1 10 (105126949014548) false = box17503_2_gram717_left := by decide +kernel

private def box17503_2_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram717_run8 0 0 1 10 (105126949014548) true).map Grid.toRows)
private def box17503_2_gram717_right : Option (Grid 11) := box17503_2_gram717_rightRows.map Grid.ofRows
private theorem box17503_2_gram717_right_eq : splitChild? row17503Orientation.signs box17503_2_gram717_run8 0 0 1 10 (105126949014548) true = box17503_2_gram717_right := by decide +kernel

private def box17503_2_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram717_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a850a8a08771a4918487a184a1a081a251))).map Grid.toRows)
private def box17503_2_gram718_run0 : Option (Grid 11) := box17503_2_gram718_run0Rows.map Grid.ofRows
private theorem box17503_2_gram718_run0_eq : (box17503_2_gram717_left.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a850a8a08771a4918487a184a1a081a251)) = box17503_2_gram718_run0 := by decide +kernel

private def box17503_2_gram718_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram718_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a8))).map Grid.toRows)
private def box17503_2_gram718_run8 : Option (Grid 11) := box17503_2_gram718_run8Rows.map Grid.ofRows
private theorem box17503_2_gram718_run8_eq : (box17503_2_gram718_run0.bind (run row17503Orientation.signs 8 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a8)) = box17503_2_gram718_run8 := by decide +kernel

private def box17503_2_gram718_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram718_run8.bind (run row17503Orientation.signs 6 0x8051502121a0512021a99276))).map Grid.toRows)
private def box17503_2_gram718_run16 : Option (Grid 11) := box17503_2_gram718_run16Rows.map Grid.ofRows
private theorem box17503_2_gram718_run16_eq : (box17503_2_gram718_run8.bind (run row17503Orientation.signs 6 0x8051502121a0512021a99276)) = box17503_2_gram718_run16 := by decide +kernel

private theorem box17503_2_gram718_run : box17503_2_gram717_left.bind (run row17503Orientation.signs 22 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a850a8a08771a4918487a184a1a081a251) = box17503_2_gram718_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a850a8a08771a4918487a184a1a081a251 box17503_2_gram718_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a8 box17503_2_gram718_run8_eq (box17503_2_gram718_run16_eq))

def box17503_2_gram718 : Tree 11 := .close 22 0x8051502121a0512021a99276a2857285a97475a174a1978182a051a850a8a08771a4918487a184a1a081a251
private theorem box17503_2_gram718_checked : box17503_2_gram718.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram717_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram718_run (by decide +kernel)

private def box17503_2_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram717_right.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a174a19381a251703151a871a4918484a1))).map Grid.toRows)
private def box17503_2_gram719_run0 : Option (Grid 11) := box17503_2_gram719_run0Rows.map Grid.ofRows
private theorem box17503_2_gram719_run0_eq : (box17503_2_gram717_right.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a174a19381a251703151a871a4918484a1)) = box17503_2_gram719_run0 := by decide +kernel

private def box17503_2_gram719_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram719_run0.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a1))).map Grid.toRows)
private def box17503_2_gram719_run8 : Option (Grid 11) := box17503_2_gram719_run8Rows.map Grid.ofRows
private theorem box17503_2_gram719_run8_eq : (box17503_2_gram719_run0.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a1)) = box17503_2_gram719_run8 := by decide +kernel

private def box17503_2_gram719_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram719_run8.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a285))).map Grid.toRows)
private def box17503_2_gram719_run16 : Option (Grid 11) := box17503_2_gram719_run16Rows.map Grid.ofRows
private theorem box17503_2_gram719_run16_eq : (box17503_2_gram719_run8.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a285)) = box17503_2_gram719_run16 := by decide +kernel

private def box17503_2_gram719_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram719_run16.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276))).map Grid.toRows)
private def box17503_2_gram719_run24 : Option (Grid 11) := box17503_2_gram719_run24Rows.map Grid.ofRows
private theorem box17503_2_gram719_run24_eq : (box17503_2_gram719_run16.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276)) = box17503_2_gram719_run24 := by decide +kernel

private def box17503_2_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram719_run24.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285))).map Grid.toRows)
private def box17503_2_gram719_run32 : Option (Grid 11) := box17503_2_gram719_run32Rows.map Grid.ofRows
private theorem box17503_2_gram719_run32_eq : (box17503_2_gram719_run24.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285)) = box17503_2_gram719_run32 := by decide +kernel

private def box17503_2_gram719_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram719_run32.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2))).map Grid.toRows)
private def box17503_2_gram719_run40 : Option (Grid 11) := box17503_2_gram719_run40Rows.map Grid.ofRows
private theorem box17503_2_gram719_run40_eq : (box17503_2_gram719_run32.bind (run row17503Orientation.signs 8 0xa941a9212130321021a99276a28597a491a4829491a2)) = box17503_2_gram719_run40 := by decide +kernel

private def box17503_2_gram719_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram719_run40.bind (run row17503Orientation.signs 3 0xa941a9212130))).map Grid.toRows)
private def box17503_2_gram719_run48 : Option (Grid 11) := box17503_2_gram719_run48Rows.map Grid.ofRows
private theorem box17503_2_gram719_run48_eq : (box17503_2_gram719_run40.bind (run row17503Orientation.signs 3 0xa941a9212130)) = box17503_2_gram719_run48 := by decide +kernel

private theorem box17503_2_gram719_run : box17503_2_gram717_right.bind (run row17503Orientation.signs 51 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a174a19381a251703151a871a4918484a1) = box17503_2_gram719_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a174a19381a251703151a871a4918484a1 box17503_2_gram719_run0_eq (run_from_eq row17503Orientation.signs 8 35 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a1 box17503_2_gram719_run8_eq (run_from_eq row17503Orientation.signs 8 27 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a285 box17503_2_gram719_run16_eq (run_from_eq row17503Orientation.signs 8 19 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276 box17503_2_gram719_run24_eq (run_from_eq row17503Orientation.signs 8 11 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285 box17503_2_gram719_run32_eq (run_from_eq row17503Orientation.signs 8 3 0xa941a9212130321021a99276a28597a491a4829491a2 box17503_2_gram719_run40_eq (box17503_2_gram719_run48_eq))))))

def box17503_2_gram719 : Tree 11 := .close 51 0xa941a9212130321021a99276a28597a491a4829491a2a98292a142a1a94121a042969276a285728591a292a14251a94182a021a09276a285728582a0a2859183938182a0a2859183938182a064a7a08797a4918375a174a19381a251703151a871a4918484a1
private theorem box17503_2_gram719_checked : box17503_2_gram719.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram717_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram719_run (by decide +kernel)

def box17503_2_gram717 : Tree 11 := .split 12 0x75a8708387a1745187a575a154a151a89183a083a3819381 1 10 (105126949014548) box17503_2_gram718 box17503_2_gram719
private theorem box17503_2_gram717_checked : box17503_2_gram717.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram711_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram717_run box17503_2_gram717_left_eq box17503_2_gram717_right_eq box17503_2_gram718_checked box17503_2_gram719_checked

def box17503_2_gram711 : Tree 11 := .split 7 0x9183938191839381918384318031 8 10 (-53481017520957) box17503_2_gram712 box17503_2_gram717
private theorem box17503_2_gram711_checked : box17503_2_gram711.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram707_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram711_run box17503_2_gram711_left_eq box17503_2_gram711_right_eq box17503_2_gram712_checked box17503_2_gram717_checked

def box17503_2_gram707 : Tree 11 := .split 0 0x0 1 8 (170531361739392) box17503_2_gram708 box17503_2_gram711
private theorem box17503_2_gram707_checked : box17503_2_gram707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram689_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram707_run box17503_2_gram707_left_eq box17503_2_gram707_right_eq box17503_2_gram708_checked box17503_2_gram711_checked

def box17503_2_gram689 : Tree 11 := .split 1 0xa371 8 10 (-66392500394355) box17503_2_gram690 box17503_2_gram707
theorem box17503_2_gram689_checked : box17503_2_gram689.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram688_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram689_run box17503_2_gram689_left_eq box17503_2_gram689_right_eq box17503_2_gram690_checked box17503_2_gram707_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
