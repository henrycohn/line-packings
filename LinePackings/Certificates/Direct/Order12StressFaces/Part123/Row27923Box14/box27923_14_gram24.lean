module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds

/-! # Gram checks for row 27923 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram10_right.bind (run row27923Orientation.signs 14 0x32104251213054713210957250212130321092732130321097833271))).map Grid.toRows)
private def box27923_14_gram24_run0 : Option (Grid 12) := box27923_14_gram24_run0Rows.map Grid.ofRows
private theorem box27923_14_gram24_run0_eq : (box27923_14_gram10_right.bind (run row27923Orientation.signs 14 0x32104251213054713210957250212130321092732130321097833271)) = box27923_14_gram24_run0 := by decide +kernel

private theorem box27923_14_gram24_run : box27923_14_gram10_right.bind (run row27923Orientation.signs 14 0x32104251213054713210957250212130321092732130321097833271) = box27923_14_gram24_run0 :=
  box27923_14_gram24_run0_eq

private def box27923_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram24_run0 0 0 1 7 (-86041236552655) false).map Grid.toRows)
private def box27923_14_gram24_left : Option (Grid 12) := box27923_14_gram24_leftRows.map Grid.ofRows
private theorem box27923_14_gram24_left_eq : splitChild? row27923Orientation.signs box27923_14_gram24_run0 0 0 1 7 (-86041236552655) false = box27923_14_gram24_left := by decide +kernel

private def box27923_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram24_run0 0 0 1 7 (-86041236552655) true).map Grid.toRows)
private def box27923_14_gram24_right : Option (Grid 12) := box27923_14_gram24_rightRows.map Grid.ofRows
private theorem box27923_14_gram24_right_eq : splitChild? row27923Orientation.signs box27923_14_gram24_run0 0 0 1 7 (-86041236552655) true = box27923_14_gram24_right := by decide +kernel

private def box27923_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram24_left.bind (run row27923Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27923_14_gram25_run0 : Option (Grid 12) := box27923_14_gram25_run0Rows.map Grid.ofRows
private theorem box27923_14_gram25_run0_eq : (box27923_14_gram24_left.bind (run row27923Orientation.signs 1 0x3271)) = box27923_14_gram25_run0 := by decide +kernel

private theorem box27923_14_gram25_run : box27923_14_gram24_left.bind (run row27923Orientation.signs 1 0x3271) = box27923_14_gram25_run0 :=
  box27923_14_gram25_run0_eq

def box27923_14_gram25 : Tree 12 := .close 1 0x3271
private theorem box27923_14_gram25_checked : box27923_14_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box27923_14_gram25_run (by decide +kernel)

private def box27923_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram24_right.bind (run row27923Orientation.signs 4 0x4031435050434371))).map Grid.toRows)
private def box27923_14_gram26_run0 : Option (Grid 12) := box27923_14_gram26_run0Rows.map Grid.ofRows
private theorem box27923_14_gram26_run0_eq : (box27923_14_gram24_right.bind (run row27923Orientation.signs 4 0x4031435050434371)) = box27923_14_gram26_run0 := by decide +kernel

private theorem box27923_14_gram26_run : box27923_14_gram24_right.bind (run row27923Orientation.signs 4 0x4031435050434371) = box27923_14_gram26_run0 :=
  box27923_14_gram26_run0_eq

private def box27923_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram26_run0 0 0 3 7 (108705542072497) false).map Grid.toRows)
private def box27923_14_gram26_left : Option (Grid 12) := box27923_14_gram26_leftRows.map Grid.ofRows
private theorem box27923_14_gram26_left_eq : splitChild? row27923Orientation.signs box27923_14_gram26_run0 0 0 3 7 (108705542072497) false = box27923_14_gram26_left := by decide +kernel

private def box27923_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram26_run0 0 0 3 7 (108705542072497) true).map Grid.toRows)
private def box27923_14_gram26_right : Option (Grid 12) := box27923_14_gram26_rightRows.map Grid.ofRows
private theorem box27923_14_gram26_right_eq : splitChild? row27923Orientation.signs box27923_14_gram26_run0 0 0 3 7 (108705542072497) true = box27923_14_gram26_right := by decide +kernel

private def box27923_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram26_left.bind (run row27923Orientation.signs 2 0x92739783))).map Grid.toRows)
private def box27923_14_gram27_run0 : Option (Grid 12) := box27923_14_gram27_run0Rows.map Grid.ofRows
private theorem box27923_14_gram27_run0_eq : (box27923_14_gram26_left.bind (run row27923Orientation.signs 2 0x92739783)) = box27923_14_gram27_run0 := by decide +kernel

private theorem box27923_14_gram27_run : box27923_14_gram26_left.bind (run row27923Orientation.signs 2 0x92739783) = box27923_14_gram27_run0 :=
  box27923_14_gram27_run0_eq

private def box27923_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram27_run0 0 0 1 7 (-78363493557788) false).map Grid.toRows)
private def box27923_14_gram27_left : Option (Grid 12) := box27923_14_gram27_leftRows.map Grid.ofRows
private theorem box27923_14_gram27_left_eq : splitChild? row27923Orientation.signs box27923_14_gram27_run0 0 0 1 7 (-78363493557788) false = box27923_14_gram27_left := by decide +kernel

private def box27923_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram27_run0 0 0 1 7 (-78363493557788) true).map Grid.toRows)
private def box27923_14_gram27_right : Option (Grid 12) := box27923_14_gram27_rightRows.map Grid.ofRows
private theorem box27923_14_gram27_right_eq : splitChild? row27923Orientation.signs box27923_14_gram27_run0 0 0 1 7 (-78363493557788) true = box27923_14_gram27_right := by decide +kernel

private def box27923_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram27_left.bind (run row27923Orientation.signs 32 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210b398b475a394a194a184b973b7539172947184715271405153215021947021303210819392838273917321739073917270325471437182715271327150717031))).map Grid.toRows)
private def box27923_14_gram28_run0 : Option (Grid 12) := box27923_14_gram28_run0Rows.map Grid.ofRows
private theorem box27923_14_gram28_run0_eq : (box27923_14_gram27_left.bind (run row27923Orientation.signs 32 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210b398b475a394a194a184b973b7539172947184715271405153215021947021303210819392838273917321739073917270325471437182715271327150717031)) = box27923_14_gram28_run0 := by decide +kernel

private def box27923_14_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram28_run0.bind (run row27923Orientation.signs 20 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210))).map Grid.toRows)
private def box27923_14_gram28_run32 : Option (Grid 12) := box27923_14_gram28_run32Rows.map Grid.ofRows
private theorem box27923_14_gram28_run32_eq : (box27923_14_gram28_run0.bind (run row27923Orientation.signs 20 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210)) = box27923_14_gram28_run32 := by decide +kernel

private theorem box27923_14_gram28_run : box27923_14_gram27_left.bind (run row27923Orientation.signs 52 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210b398b475a394a194a184b973b7539172947184715271405153215021947021303210819392838273917321739073917270325471437182715271327150717031) = box27923_14_gram28_run32 :=
  run_from_eq row27923Orientation.signs 32 20 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210b398b475a394a194a184b973b7539172947184715271405153215021947021303210819392838273917321739073917270325471437182715271327150717031 box27923_14_gram28_run0_eq (box27923_14_gram28_run32_eq)

def box27923_14_gram28 : Tree 12 := .close 52 0x42a9a2b6a295a574928395738273b253ba434372a742a791a2919471527142715321947021303210b398b475a394a194a184b973b7539172947184715271405153215021947021303210819392838273917321739073917270325471437182715271327150717031
private theorem box27923_14_gram28_checked : box27923_14_gram28.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram27_left = true :=
  Tree.checkToFrom_close_eq box27923_14_gram28_run (by decide +kernel)

private def box27923_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram27_right.bind (run row27923Orientation.signs 25 0x42a9a2b692a5a295a574a793ba53a543a352a395a295a574a742a791a291a194947195739173b25354715371437152714271))).map Grid.toRows)
private def box27923_14_gram29_run0 : Option (Grid 12) := box27923_14_gram29_run0Rows.map Grid.ofRows
private theorem box27923_14_gram29_run0_eq : (box27923_14_gram27_right.bind (run row27923Orientation.signs 25 0x42a9a2b692a5a295a574a793ba53a543a352a395a295a574a742a791a291a194947195739173b25354715371437152714271)) = box27923_14_gram29_run0 := by decide +kernel

private theorem box27923_14_gram29_run : box27923_14_gram27_right.bind (run row27923Orientation.signs 25 0x42a9a2b692a5a295a574a793ba53a543a352a395a295a574a742a791a291a194947195739173b25354715371437152714271) = box27923_14_gram29_run0 :=
  box27923_14_gram29_run0_eq

def box27923_14_gram29 : Tree 12 := .close 25 0x42a9a2b692a5a295a574a793ba53a543a352a395a295a574a742a791a291a194947195739173b25354715371437152714271
private theorem box27923_14_gram29_checked : box27923_14_gram29.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27923_14_gram29_run (by decide +kernel)

def box27923_14_gram27 : Tree 12 := .split 2 0x92739783 1 7 (-78363493557788) box27923_14_gram28 box27923_14_gram29
private theorem box27923_14_gram27_checked : box27923_14_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27923_14_gram27_run box27923_14_gram27_left_eq box27923_14_gram27_right_eq box27923_14_gram28_checked box27923_14_gram29_checked

private def box27923_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram26_right.bind (run row27923Orientation.signs 32 0x91a4a194a1929172a2919470945021303210a1849283957382739173907350439172703243717321532150214350213032105297978392839573827321735043713243713271))).map Grid.toRows)
private def box27923_14_gram30_run0 : Option (Grid 12) := box27923_14_gram30_run0Rows.map Grid.ofRows
private theorem box27923_14_gram30_run0_eq : (box27923_14_gram26_right.bind (run row27923Orientation.signs 32 0x91a4a194a1929172a2919470945021303210a1849283957382739173907350439172703243717321532150214350213032105297978392839573827321735043713243713271)) = box27923_14_gram30_run0 := by decide +kernel

private def box27923_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram30_run0.bind (run row27923Orientation.signs 3 0x91a4a194a192))).map Grid.toRows)
private def box27923_14_gram30_run32 : Option (Grid 12) := box27923_14_gram30_run32Rows.map Grid.ofRows
private theorem box27923_14_gram30_run32_eq : (box27923_14_gram30_run0.bind (run row27923Orientation.signs 3 0x91a4a194a192)) = box27923_14_gram30_run32 := by decide +kernel

private theorem box27923_14_gram30_run : box27923_14_gram26_right.bind (run row27923Orientation.signs 35 0x91a4a194a1929172a2919470945021303210a1849283957382739173907350439172703243717321532150214350213032105297978392839573827321735043713243713271) = box27923_14_gram30_run32 :=
  run_from_eq row27923Orientation.signs 32 3 0x91a4a194a1929172a2919470945021303210a1849283957382739173907350439172703243717321532150214350213032105297978392839573827321735043713243713271 box27923_14_gram30_run0_eq (box27923_14_gram30_run32_eq)

def box27923_14_gram30 : Tree 12 := .close 35 0x91a4a194a1929172a2919470945021303210a1849283957382739173907350439172703243717321532150214350213032105297978392839573827321735043713243713271
private theorem box27923_14_gram30_checked : box27923_14_gram30.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27923_14_gram30_run (by decide +kernel)

def box27923_14_gram26 : Tree 12 := .split 4 0x4031435050434371 3 7 (108705542072497) box27923_14_gram27 box27923_14_gram30
private theorem box27923_14_gram26_checked : box27923_14_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box27923_14_gram26_run box27923_14_gram26_left_eq box27923_14_gram26_right_eq box27923_14_gram27_checked box27923_14_gram30_checked

def box27923_14_gram24 : Tree 12 := .split 14 0x32104251213054713210957250212130321092732130321097833271 1 7 (-86041236552655) box27923_14_gram25 box27923_14_gram26
theorem box27923_14_gram24_checked : box27923_14_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box27923_14_gram24_run box27923_14_gram24_left_eq box27923_14_gram24_right_eq box27923_14_gram25_checked box27923_14_gram26_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
