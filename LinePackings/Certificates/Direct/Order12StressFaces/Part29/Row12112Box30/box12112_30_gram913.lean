module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram873_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132))).map Grid.toRows)
private def box12112_30_gram913_run0 : Option (Grid 12) := box12112_30_gram913_run0Rows.map Grid.ofRows
private theorem box12112_30_gram913_run0_eq : (box12112_30_gram873_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132)) = box12112_30_gram913_run0 := by decide +kernel

private theorem box12112_30_gram913_run : box12112_30_gram873_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132) = box12112_30_gram913_run0 :=
  box12112_30_gram913_run0_eq

private def box12112_30_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram913_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram913_left : Option (Grid 12) := box12112_30_gram913_leftRows.map Grid.ofRows
private theorem box12112_30_gram913_left_eq : splitChild? row12112Orientation.signs box12112_30_gram913_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram913_left := by decide +kernel

private def box12112_30_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram913_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram913_right : Option (Grid 12) := box12112_30_gram913_rightRows.map Grid.ofRows
private theorem box12112_30_gram913_right_eq : splitChild? row12112Orientation.signs box12112_30_gram913_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram913_right := by decide +kernel

private theorem box12112_30_gram914_run : box12112_30_gram913_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram913_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram913_left

private def box12112_30_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram913_left 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram914_left : Option (Grid 12) := box12112_30_gram914_leftRows.map Grid.ofRows
private theorem box12112_30_gram914_left_eq : splitChild? row12112Orientation.signs box12112_30_gram913_left 0 0 2 3 (65741698045356) false = box12112_30_gram914_left := by decide +kernel

private def box12112_30_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram913_left 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram914_right : Option (Grid 12) := box12112_30_gram914_rightRows.map Grid.ofRows
private theorem box12112_30_gram914_right_eq : splitChild? row12112Orientation.signs box12112_30_gram913_left 0 0 2 3 (65741698045356) true = box12112_30_gram914_right := by decide +kernel

private def box12112_30_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram914_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b362b263b372b36272858673b2637632927182317521728572837183b06281528132513260322130))).map Grid.toRows)
private def box12112_30_gram915_run0 : Option (Grid 12) := box12112_30_gram915_run0Rows.map Grid.ofRows
private theorem box12112_30_gram915_run0_eq : (box12112_30_gram914_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b362b263b372b36272858673b2637632927182317521728572837183b06281528132513260322130)) = box12112_30_gram915_run0 := by decide +kernel

private theorem box12112_30_gram915_run : box12112_30_gram914_left.bind (run row12112Orientation.signs 25 0xb263b372b362b263b372b362b263b372b36272858673b2637632927182317521728572837183b06281528132513260322130) = box12112_30_gram915_run0 :=
  box12112_30_gram915_run0_eq

private def box12112_30_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram915_run0 0 0 3 6 (103929748701853) false).map Grid.toRows)
private def box12112_30_gram915_left : Option (Grid 12) := box12112_30_gram915_leftRows.map Grid.ofRows
private theorem box12112_30_gram915_left_eq : splitChild? row12112Orientation.signs box12112_30_gram915_run0 0 0 3 6 (103929748701853) false = box12112_30_gram915_left := by decide +kernel

private def box12112_30_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram915_run0 0 0 3 6 (103929748701853) true).map Grid.toRows)
private def box12112_30_gram915_right : Option (Grid 12) := box12112_30_gram915_rightRows.map Grid.ofRows
private theorem box12112_30_gram915_right_eq : splitChild? row12112Orientation.signs box12112_30_gram915_run0 0 0 3 6 (103929748701853) true = box12112_30_gram915_right := by decide +kernel

private def box12112_30_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram915_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b132513243916481403184ba53b8a2b893b6a8b57285b873b5637563b26376b2b372b3624391b980a194b8738673b263b063b372b36293629162906280627632653261326032))).map Grid.toRows)
private def box12112_30_gram916_run0 : Option (Grid 12) := box12112_30_gram916_run0Rows.map Grid.ofRows
private theorem box12112_30_gram916_run0_eq : (box12112_30_gram915_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b132513243916481403184ba53b8a2b893b6a8b57285b873b5637563b26376b2b372b3624391b980a194b8738673b263b063b372b36293629162906280627632653261326032)) = box12112_30_gram916_run0 := by decide +kernel

private def box12112_30_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram916_run0.bind (run row12112Orientation.signs 23 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b13251324391))).map Grid.toRows)
private def box12112_30_gram916_run32 : Option (Grid 12) := box12112_30_gram916_run32Rows.map Grid.ofRows
private theorem box12112_30_gram916_run32_eq : (box12112_30_gram916_run0.bind (run row12112Orientation.signs 23 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b13251324391)) = box12112_30_gram916_run32 := by decide +kernel

private theorem box12112_30_gram916_run : box12112_30_gram915_left.bind (run row12112Orientation.signs 55 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b132513243916481403184ba53b8a2b893b6a8b57285b873b5637563b26376b2b372b3624391b980a194b8738673b263b063b372b36293629162906280627632653261326032) = box12112_30_gram916_run32 :=
  run_from_eq row12112Orientation.signs 32 23 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b132513243916481403184ba53b8a2b893b6a8b57285b873b5637563b26376b2b372b3624391b980a194b8738673b263b063b372b36293629162906280627632653261326032 box12112_30_gram916_run0_eq (box12112_30_gram916_run32_eq)

def box12112_30_gram916 : Tree 12 := .close 55 0xb1a4a152b432b13242514321421051baa2b85496a8b542a59583b873b563b263b372b362a1526532b132513243916481403184ba53b8a2b893b6a8b57285b873b5637563b26376b2b372b3624391b980a194b8738673b263b063b372b36293629162906280627632653261326032
private theorem box12112_30_gram916_checked : box12112_30_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram915_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram916_run (by decide +kernel)

private def box12112_30_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram915_right.bind (run row12112Orientation.signs 5 0x803232b6b372b263b362))).map Grid.toRows)
private def box12112_30_gram917_run0 : Option (Grid 12) := box12112_30_gram917_run0Rows.map Grid.ofRows
private theorem box12112_30_gram917_run0_eq : (box12112_30_gram915_right.bind (run row12112Orientation.signs 5 0x803232b6b372b263b362)) = box12112_30_gram917_run0 := by decide +kernel

private theorem box12112_30_gram917_run : box12112_30_gram915_right.bind (run row12112Orientation.signs 5 0x803232b6b372b263b362) = box12112_30_gram917_run0 :=
  box12112_30_gram917_run0_eq

def box12112_30_gram917 : Tree 12 := .close 5 0x803232b6b372b263b362
private theorem box12112_30_gram917_checked : box12112_30_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram915_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram917_run (by decide +kernel)

def box12112_30_gram915 : Tree 12 := .split 25 0xb263b372b362b263b372b362b263b372b36272858673b2637632927182317521728572837183b06281528132513260322130 3 6 (103929748701853) box12112_30_gram916 box12112_30_gram917
private theorem box12112_30_gram915_checked : box12112_30_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram914_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram915_run box12112_30_gram915_left_eq box12112_30_gram915_right_eq box12112_30_gram916_checked box12112_30_gram917_checked

private def box12112_30_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram914_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_30_gram918_run0 : Option (Grid 12) := box12112_30_gram918_run0Rows.map Grid.ofRows
private theorem box12112_30_gram918_run0_eq : (box12112_30_gram914_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_30_gram918_run0 := by decide +kernel

private theorem box12112_30_gram918_run : box12112_30_gram914_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_30_gram918_run0 :=
  box12112_30_gram918_run0_eq

def box12112_30_gram918 : Tree 12 := .close 1 0x8032
private theorem box12112_30_gram918_checked : box12112_30_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram914_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram918_run (by decide +kernel)

def box12112_30_gram914 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram915 box12112_30_gram918
private theorem box12112_30_gram914_checked : box12112_30_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram913_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram914_run box12112_30_gram914_left_eq box12112_30_gram914_right_eq box12112_30_gram915_checked box12112_30_gram918_checked

private def box12112_30_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram913_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b3627285b263))).map Grid.toRows)
private def box12112_30_gram919_run0 : Option (Grid 12) := box12112_30_gram919_run0Rows.map Grid.ofRows
private theorem box12112_30_gram919_run0_eq : (box12112_30_gram913_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b3627285b263)) = box12112_30_gram919_run0 := by decide +kernel

private theorem box12112_30_gram919_run : box12112_30_gram913_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b3627285b263) = box12112_30_gram919_run0 :=
  box12112_30_gram919_run0_eq

private def box12112_30_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram919_run0 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram919_left : Option (Grid 12) := box12112_30_gram919_leftRows.map Grid.ofRows
private theorem box12112_30_gram919_left_eq : splitChild? row12112Orientation.signs box12112_30_gram919_run0 0 0 2 3 (65741698045356) false = box12112_30_gram919_left := by decide +kernel

private def box12112_30_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram919_run0 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram919_right : Option (Grid 12) := box12112_30_gram919_rightRows.map Grid.ofRows
private theorem box12112_30_gram919_right_eq : splitChild? row12112Orientation.signs box12112_30_gram919_run0 0 0 2 3 (65741698045356) true = box12112_30_gram919_right := by decide +kernel

private def box12112_30_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram919_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263b37293729172b362b532b980728572b3b873b263b372b3627132b032752172b3b263b063b372b36272857563b2637263b372b362906265325132603292712130))).map Grid.toRows)
private def box12112_30_gram920_run0 : Option (Grid 12) := box12112_30_gram920_run0Rows.map Grid.ofRows
private theorem box12112_30_gram920_run0_eq : (box12112_30_gram919_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263b37293729172b362b532b980728572b3b873b263b372b3627132b032752172b3b263b063b372b36272857563b2637263b372b362906265325132603292712130)) = box12112_30_gram920_run0 := by decide +kernel

private def box12112_30_gram920_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram920_run0.bind (run row12112Orientation.signs 24 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263))).map Grid.toRows)
private def box12112_30_gram920_run32 : Option (Grid 12) := box12112_30_gram920_run32Rows.map Grid.ofRows
private theorem box12112_30_gram920_run32_eq : (box12112_30_gram920_run0.bind (run row12112Orientation.signs 24 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263)) = box12112_30_gram920_run32 := by decide +kernel

private theorem box12112_30_gram920_run : box12112_30_gram919_left.bind (run row12112Orientation.signs 56 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263b37293729172b362b532b980728572b3b873b263b372b3627132b032752172b3b263b063b372b36272857563b2637263b372b362906265325132603292712130) = box12112_30_gram920_run32 :=
  run_from_eq row12112Orientation.signs 32 24 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263b37293729172b362b532b980728572b3b873b263b372b3627132b032752172b3b263b063b372b36272857563b2637263b372b362906265325132603292712130 box12112_30_gram920_run0_eq (box12112_30_gram920_run32_eq)

def box12112_30_gram920 : Tree 12 := .close 56 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a5b583b873b263b3724391a2b893b6a8b572b3b583b873b263b37293729172b362b532b980728572b3b873b263b372b3627132b032752172b3b263b063b372b36272857563b2637263b372b362906265325132603292712130
private theorem box12112_30_gram920_checked : box12112_30_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram919_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram920_run (by decide +kernel)

private def box12112_30_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram919_right.bind (run row12112Orientation.signs 32 0xb873b263b372b362b032b263b372b362b263b372b3624210b263b372b36240317285b263b063b372b36243917521728572837563b263b372b36293629162b0629062653261325132603292712130))).map Grid.toRows)
private def box12112_30_gram921_run0 : Option (Grid 12) := box12112_30_gram921_run0Rows.map Grid.ofRows
private theorem box12112_30_gram921_run0_eq : (box12112_30_gram919_right.bind (run row12112Orientation.signs 32 0xb873b263b372b362b032b263b372b362b263b372b3624210b263b372b36240317285b263b063b372b36243917521728572837563b263b372b36293629162b0629062653261325132603292712130)) = box12112_30_gram921_run0 := by decide +kernel

private def box12112_30_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram921_run0.bind (run row12112Orientation.signs 7 0xb873b263b372b362b032b263b372))).map Grid.toRows)
private def box12112_30_gram921_run32 : Option (Grid 12) := box12112_30_gram921_run32Rows.map Grid.ofRows
private theorem box12112_30_gram921_run32_eq : (box12112_30_gram921_run0.bind (run row12112Orientation.signs 7 0xb873b263b372b362b032b263b372)) = box12112_30_gram921_run32 := by decide +kernel

private theorem box12112_30_gram921_run : box12112_30_gram919_right.bind (run row12112Orientation.signs 39 0xb873b263b372b362b032b263b372b362b263b372b3624210b263b372b36240317285b263b063b372b36243917521728572837563b263b372b36293629162b0629062653261325132603292712130) = box12112_30_gram921_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb873b263b372b362b032b263b372b362b263b372b3624210b263b372b36240317285b263b063b372b36243917521728572837563b263b372b36293629162b0629062653261325132603292712130 box12112_30_gram921_run0_eq (box12112_30_gram921_run32_eq)

private def box12112_30_gram921_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram921_run32 0 0 3 6 (103929748701853) false).map Grid.toRows)
private def box12112_30_gram921_left : Option (Grid 12) := box12112_30_gram921_leftRows.map Grid.ofRows
private theorem box12112_30_gram921_left_eq : splitChild? row12112Orientation.signs box12112_30_gram921_run32 0 0 3 6 (103929748701853) false = box12112_30_gram921_left := by decide +kernel

private def box12112_30_gram921_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram921_run32 0 0 3 6 (103929748701853) true).map Grid.toRows)
private def box12112_30_gram921_right : Option (Grid 12) := box12112_30_gram921_rightRows.map Grid.ofRows
private theorem box12112_30_gram921_right_eq : splitChild? row12112Orientation.signs box12112_30_gram921_run32 0 0 3 6 (103929748701853) true = box12112_30_gram921_right := by decide +kernel

private def box12112_30_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram921_left.bind (run row12112Orientation.signs 21 0x4391b873b263b372b362b263b372b263b372b36293629271b2637263b372a1947683b263916265326132))).map Grid.toRows)
private def box12112_30_gram922_run0 : Option (Grid 12) := box12112_30_gram922_run0Rows.map Grid.ofRows
private theorem box12112_30_gram922_run0_eq : (box12112_30_gram921_left.bind (run row12112Orientation.signs 21 0x4391b873b263b372b362b263b372b263b372b36293629271b2637263b372a1947683b263916265326132)) = box12112_30_gram922_run0 := by decide +kernel

private theorem box12112_30_gram922_run : box12112_30_gram921_left.bind (run row12112Orientation.signs 21 0x4391b873b263b372b362b263b372b263b372b36293629271b2637263b372a1947683b263916265326132) = box12112_30_gram922_run0 :=
  box12112_30_gram922_run0_eq

private def box12112_30_gram922_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram922_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram922_left : Option (Grid 12) := box12112_30_gram922_leftRows.map Grid.ofRows
private theorem box12112_30_gram922_left_eq : splitChild? row12112Orientation.signs box12112_30_gram922_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram922_left := by decide +kernel

private def box12112_30_gram922_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram922_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram922_right : Option (Grid 12) := box12112_30_gram922_rightRows.map Grid.ofRows
private theorem box12112_30_gram922_right_eq : splitChild? row12112Orientation.signs box12112_30_gram922_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram922_right := by decide +kernel

private def box12112_30_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram922_left.bind (run row12112Orientation.signs 17 0xb241b4214296b1326451425154bab372b43251324321421072854253b58253824031))).map Grid.toRows)
private def box12112_30_gram923_run0 : Option (Grid 12) := box12112_30_gram923_run0Rows.map Grid.ofRows
private theorem box12112_30_gram923_run0_eq : (box12112_30_gram922_left.bind (run row12112Orientation.signs 17 0xb241b4214296b1326451425154bab372b43251324321421072854253b58253824031)) = box12112_30_gram923_run0 := by decide +kernel

private theorem box12112_30_gram923_run : box12112_30_gram922_left.bind (run row12112Orientation.signs 17 0xb241b4214296b1326451425154bab372b43251324321421072854253b58253824031) = box12112_30_gram923_run0 :=
  box12112_30_gram923_run0_eq

def box12112_30_gram923 : Tree 12 := .close 17 0xb241b4214296b1326451425154bab372b43251324321421072854253b58253824031
private theorem box12112_30_gram923_checked : box12112_30_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram922_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram923_run (by decide +kernel)

private def box12112_30_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram922_right.bind (run row12112Orientation.signs 32 0xb64343b2b372b432643242b143514251b421b32154ba51bab1a4a152b432b13243214210a2b8a8b542a5b873b563b263b37243914031a2b893b6a8b57285b873b563b263b982b582b372b362))).map Grid.toRows)
private def box12112_30_gram924_run0 : Option (Grid 12) := box12112_30_gram924_run0Rows.map Grid.ofRows
private theorem box12112_30_gram924_run0_eq : (box12112_30_gram922_right.bind (run row12112Orientation.signs 32 0xb64343b2b372b432643242b143514251b421b32154ba51bab1a4a152b432b13243214210a2b8a8b542a5b873b563b263b37243914031a2b893b6a8b57285b873b563b263b982b582b372b362)) = box12112_30_gram924_run0 := by decide +kernel

private def box12112_30_gram924_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram924_run0.bind (run row12112Orientation.signs 6 0xb64343b2b372b432643242b1))).map Grid.toRows)
private def box12112_30_gram924_run32 : Option (Grid 12) := box12112_30_gram924_run32Rows.map Grid.ofRows
private theorem box12112_30_gram924_run32_eq : (box12112_30_gram924_run0.bind (run row12112Orientation.signs 6 0xb64343b2b372b432643242b1)) = box12112_30_gram924_run32 := by decide +kernel

private theorem box12112_30_gram924_run : box12112_30_gram922_right.bind (run row12112Orientation.signs 38 0xb64343b2b372b432643242b143514251b421b32154ba51bab1a4a152b432b13243214210a2b8a8b542a5b873b563b263b37243914031a2b893b6a8b57285b873b563b263b982b582b372b362) = box12112_30_gram924_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xb64343b2b372b432643242b143514251b421b32154ba51bab1a4a152b432b13243214210a2b8a8b542a5b873b563b263b37243914031a2b893b6a8b57285b873b563b263b982b582b372b362 box12112_30_gram924_run0_eq (box12112_30_gram924_run32_eq)

def box12112_30_gram924 : Tree 12 := .close 38 0xb64343b2b372b432643242b143514251b421b32154ba51bab1a4a152b432b13243214210a2b8a8b542a5b873b563b263b37243914031a2b893b6a8b57285b873b563b263b982b582b372b362
private theorem box12112_30_gram924_checked : box12112_30_gram924.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram922_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram924_run (by decide +kernel)

def box12112_30_gram922 : Tree 12 := .split 21 0x4391b873b263b372b362b263b372b263b372b36293629271b2637263b372a1947683b263916265326132 2 8 (-130922616308686) box12112_30_gram923 box12112_30_gram924
private theorem box12112_30_gram922_checked : box12112_30_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram921_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram922_run box12112_30_gram922_left_eq box12112_30_gram922_right_eq box12112_30_gram923_checked box12112_30_gram924_checked

private def box12112_30_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram921_right.bind (run row12112Orientation.signs 32 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b13243914031a2b893b6a8b5b583b873b563b2634253b372b36265324391b98093b65386a194b8738673b2637263b063b372b3629162b06290627632653261326032b980))).map Grid.toRows)
private def box12112_30_gram925_run0 : Option (Grid 12) := box12112_30_gram925_run0Rows.map Grid.ofRows
private theorem box12112_30_gram925_run0_eq : (box12112_30_gram921_right.bind (run row12112Orientation.signs 32 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b13243914031a2b893b6a8b5b583b873b563b2634253b372b36265324391b98093b65386a194b8738673b2637263b063b372b3629162b06290627632653261326032b980)) = box12112_30_gram925_run0 := by decide +kernel

private def box12112_30_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram925_run0.bind (run row12112Orientation.signs 14 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b1324391))).map Grid.toRows)
private def box12112_30_gram925_run32 : Option (Grid 12) := box12112_30_gram925_run32Rows.map Grid.ofRows
private theorem box12112_30_gram925_run32_eq : (box12112_30_gram925_run0.bind (run row12112Orientation.signs 14 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b1324391)) = box12112_30_gram925_run32 := by decide +kernel

private theorem box12112_30_gram925_run : box12112_30_gram921_right.bind (run row12112Orientation.signs 46 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b13243914031a2b893b6a8b5b583b873b563b2634253b372b36265324391b98093b65386a194b8738673b2637263b063b372b3629162b06290627632653261326032b980) = box12112_30_gram925_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b13243914031a2b893b6a8b5b583b873b563b2634253b372b36265324391b98093b65386a194b8738673b2637263b063b372b3629162b06290627632653261326032b980 box12112_30_gram925_run0_eq (box12112_30_gram925_run32_eq)

def box12112_30_gram925 : Tree 12 := .close 46 0xb1a4a152b421b48084ba42a5b873b263b063b372b362b432b13243914031a2b893b6a8b5b583b873b563b2634253b372b36265324391b98093b65386a194b8738673b2637263b063b372b3629162b06290627632653261326032b980
private theorem box12112_30_gram925_checked : box12112_30_gram925.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram921_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram925_run (by decide +kernel)

def box12112_30_gram921 : Tree 12 := .split 39 0xb873b263b372b362b032b263b372b362b263b372b3624210b263b372b36240317285b263b063b372b36243917521728572837563b263b372b36293629162b0629062653261325132603292712130 3 6 (103929748701853) box12112_30_gram922 box12112_30_gram925
private theorem box12112_30_gram921_checked : box12112_30_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram919_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram921_run box12112_30_gram921_left_eq box12112_30_gram921_right_eq box12112_30_gram922_checked box12112_30_gram925_checked

def box12112_30_gram919 : Tree 12 := .split 7 0xb263b372b263b372b3627285b263 2 3 (65741698045356) box12112_30_gram920 box12112_30_gram921
private theorem box12112_30_gram919_checked : box12112_30_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram913_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram919_run box12112_30_gram919_left_eq box12112_30_gram919_right_eq box12112_30_gram920_checked box12112_30_gram921_checked

def box12112_30_gram913 : Tree 12 := .split 7 0xb173756372637683516265326132 2 8 (-142149976792584) box12112_30_gram914 box12112_30_gram919
theorem box12112_30_gram913_checked : box12112_30_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram873_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram913_run box12112_30_gram913_left_eq box12112_30_gram913_right_eq box12112_30_gram914_checked box12112_30_gram919_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
