module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram875_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132))).map Grid.toRows)
private def box12112_29_gram911_run0 : Option (Grid 12) := box12112_29_gram911_run0Rows.map Grid.ofRows
private theorem box12112_29_gram911_run0_eq : (box12112_29_gram875_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132)) = box12112_29_gram911_run0 := by decide +kernel

private theorem box12112_29_gram911_run : box12112_29_gram875_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132) = box12112_29_gram911_run0 :=
  box12112_29_gram911_run0_eq

private def box12112_29_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram911_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram911_left : Option (Grid 12) := box12112_29_gram911_leftRows.map Grid.ofRows
private theorem box12112_29_gram911_left_eq : splitChild? row12112Orientation.signs box12112_29_gram911_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram911_left := by decide +kernel

private def box12112_29_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram911_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram911_right : Option (Grid 12) := box12112_29_gram911_rightRows.map Grid.ofRows
private theorem box12112_29_gram911_right_eq : splitChild? row12112Orientation.signs box12112_29_gram911_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram911_right := by decide +kernel

private theorem box12112_29_gram912_run : box12112_29_gram911_left.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram911_left :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram911_left

private def box12112_29_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram911_left 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram912_left : Option (Grid 12) := box12112_29_gram912_leftRows.map Grid.ofRows
private theorem box12112_29_gram912_left_eq : splitChild? row12112Orientation.signs box12112_29_gram911_left 0 0 2 3 (65621689407878) false = box12112_29_gram912_left := by decide +kernel

private def box12112_29_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram911_left 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram912_right : Option (Grid 12) := box12112_29_gram912_rightRows.map Grid.ofRows
private theorem box12112_29_gram912_right_eq : splitChild? row12112Orientation.signs box12112_29_gram911_left 0 0 2 3 (65621689407878) true = box12112_29_gram912_right := by decide +kernel

private def box12112_29_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram912_left.bind (run row12112Orientation.signs 27 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b2639271823175217285728371838152813251322130))).map Grid.toRows)
private def box12112_29_gram913_run0 : Option (Grid 12) := box12112_29_gram913_run0Rows.map Grid.ofRows
private theorem box12112_29_gram913_run0_eq : (box12112_29_gram912_left.bind (run row12112Orientation.signs 27 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b2639271823175217285728371838152813251322130)) = box12112_29_gram913_run0 := by decide +kernel

private theorem box12112_29_gram913_run : box12112_29_gram912_left.bind (run row12112Orientation.signs 27 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b2639271823175217285728371838152813251322130) = box12112_29_gram913_run0 :=
  box12112_29_gram913_run0_eq

private def box12112_29_gram913_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram913_run0 0 0 3 6 (103608754035414) false).map Grid.toRows)
private def box12112_29_gram913_left : Option (Grid 12) := box12112_29_gram913_leftRows.map Grid.ofRows
private theorem box12112_29_gram913_left_eq : splitChild? row12112Orientation.signs box12112_29_gram913_run0 0 0 3 6 (103608754035414) false = box12112_29_gram913_left := by decide +kernel

private def box12112_29_gram913_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram913_run0 0 0 3 6 (103608754035414) true).map Grid.toRows)
private def box12112_29_gram913_right : Option (Grid 12) := box12112_29_gram913_rightRows.map Grid.ofRows
private theorem box12112_29_gram913_right_eq : splitChild? row12112Orientation.signs box12112_29_gram913_run0 0 0 3 6 (103608754035414) true = box12112_29_gram913_right := by decide +kernel

private def box12112_29_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram913_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5b5839583b873b372b362a1524391a2b893b6a8b5b873b563b263b372b9807285a194b8737563b263b06376b2b372b3629362916290626532b1326132b0326032))).map Grid.toRows)
private def box12112_29_gram914_run0 : Option (Grid 12) := box12112_29_gram914_run0Rows.map Grid.ofRows
private theorem box12112_29_gram914_run0_eq : (box12112_29_gram913_left.bind (run row12112Orientation.signs 32 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5b5839583b873b372b362a1524391a2b893b6a8b5b873b563b263b372b9807285a194b8737563b263b06376b2b372b3629362916290626532b1326132b0326032)) = box12112_29_gram914_run0 := by decide +kernel

private def box12112_29_gram914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram914_run0.bind (run row12112Orientation.signs 12 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5))).map Grid.toRows)
private def box12112_29_gram914_run32 : Option (Grid 12) := box12112_29_gram914_run32Rows.map Grid.ofRows
private theorem box12112_29_gram914_run32_eq : (box12112_29_gram914_run0.bind (run row12112Orientation.signs 12 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5)) = box12112_29_gram914_run32 := by decide +kernel

private theorem box12112_29_gram914_run : box12112_29_gram913_left.bind (run row12112Orientation.signs 44 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5b5839583b873b372b362a1524391a2b893b6a8b5b873b563b263b372b9807285a194b8737563b263b06376b2b372b3629362916290626532b1326132b0326032) = box12112_29_gram914_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5b5839583b873b372b362a1524391a2b893b6a8b5b873b563b263b372b9807285a194b8737563b263b06376b2b372b3629362916290626532b1326132b0326032 box12112_29_gram914_run0_eq (box12112_29_gram914_run32_eq)

def box12112_29_gram914 : Tree 12 := .close 44 0xb1a4a152b432b13242514321421051baa2b85496a8b542a5b5839583b873b372b362a1524391a2b893b6a8b5b873b563b263b372b9807285a194b8737563b263b06376b2b372b3629362916290626532b1326132b0326032
private theorem box12112_29_gram914_checked : box12112_29_gram914.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram913_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram914_run (by decide +kernel)

private def box12112_29_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram913_right.bind (run row12112Orientation.signs 32 0xb941b421b980213032b6429642a591a4b183b873b063b372b1729172b3629062a15280525132503253b8a2b89286a8b5728582b372b3b583b8738673b5637563b263506376b2b372b362b062763265326032))).map Grid.toRows)
private def box12112_29_gram915_run0 : Option (Grid 12) := box12112_29_gram915_run0Rows.map Grid.ofRows
private theorem box12112_29_gram915_run0_eq : (box12112_29_gram913_right.bind (run row12112Orientation.signs 32 0xb941b421b980213032b6429642a591a4b183b873b063b372b1729172b3629062a15280525132503253b8a2b89286a8b5728582b372b3b583b8738673b5637563b263506376b2b372b362b062763265326032)) = box12112_29_gram915_run0 := by decide +kernel

private def box12112_29_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram915_run0.bind (run row12112Orientation.signs 9 0xb941b421b980213032b6429642a591a4b183))).map Grid.toRows)
private def box12112_29_gram915_run32 : Option (Grid 12) := box12112_29_gram915_run32Rows.map Grid.ofRows
private theorem box12112_29_gram915_run32_eq : (box12112_29_gram915_run0.bind (run row12112Orientation.signs 9 0xb941b421b980213032b6429642a591a4b183)) = box12112_29_gram915_run32 := by decide +kernel

private theorem box12112_29_gram915_run : box12112_29_gram913_right.bind (run row12112Orientation.signs 41 0xb941b421b980213032b6429642a591a4b183b873b063b372b1729172b3629062a15280525132503253b8a2b89286a8b5728582b372b3b583b8738673b5637563b263506376b2b372b362b062763265326032) = box12112_29_gram915_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb941b421b980213032b6429642a591a4b183b873b063b372b1729172b3629062a15280525132503253b8a2b89286a8b5728582b372b3b583b8738673b5637563b263506376b2b372b362b062763265326032 box12112_29_gram915_run0_eq (box12112_29_gram915_run32_eq)

def box12112_29_gram915 : Tree 12 := .close 41 0xb941b421b980213032b6429642a591a4b183b873b063b372b1729172b3629062a15280525132503253b8a2b89286a8b5728582b372b3b583b8738673b5637563b263506376b2b372b362b062763265326032
private theorem box12112_29_gram915_checked : box12112_29_gram915.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram913_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram915_run (by decide +kernel)

def box12112_29_gram913 : Tree 12 := .split 27 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372b3627285b2639271823175217285728371838152813251322130 3 6 (103608754035414) box12112_29_gram914 box12112_29_gram915
private theorem box12112_29_gram913_checked : box12112_29_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram912_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram913_run box12112_29_gram913_left_eq box12112_29_gram913_right_eq box12112_29_gram914_checked box12112_29_gram915_checked

private def box12112_29_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram912_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_29_gram916_run0 : Option (Grid 12) := box12112_29_gram916_run0Rows.map Grid.ofRows
private theorem box12112_29_gram916_run0_eq : (box12112_29_gram912_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_29_gram916_run0 := by decide +kernel

private theorem box12112_29_gram916_run : box12112_29_gram912_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_29_gram916_run0 :=
  box12112_29_gram916_run0_eq

def box12112_29_gram916 : Tree 12 := .close 1 0x8032
private theorem box12112_29_gram916_checked : box12112_29_gram916.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram912_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram916_run (by decide +kernel)

def box12112_29_gram912 : Tree 12 := .split 0 0x0 2 3 (65621689407878) box12112_29_gram913 box12112_29_gram916
private theorem box12112_29_gram912_checked : box12112_29_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram911_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram912_run box12112_29_gram912_left_eq box12112_29_gram912_right_eq box12112_29_gram913_checked box12112_29_gram916_checked

private def box12112_29_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram911_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b362b263b372b263b372b362b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_29_gram917_run0 : Option (Grid 12) := box12112_29_gram917_run0Rows.map Grid.ofRows
private theorem box12112_29_gram917_run0_eq : (box12112_29_gram911_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b362b263b372b263b372b362b263b372b263b372b2637285)) = box12112_29_gram917_run0 := by decide +kernel

private theorem box12112_29_gram917_run : box12112_29_gram911_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b362b263b372b263b372b362b263b372b263b372b2637285) = box12112_29_gram917_run0 :=
  box12112_29_gram917_run0_eq

private def box12112_29_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram917_run0 0 0 2 3 (65621689407878) false).map Grid.toRows)
private def box12112_29_gram917_left : Option (Grid 12) := box12112_29_gram917_leftRows.map Grid.ofRows
private theorem box12112_29_gram917_left_eq : splitChild? row12112Orientation.signs box12112_29_gram917_run0 0 0 2 3 (65621689407878) false = box12112_29_gram917_left := by decide +kernel

private def box12112_29_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram917_run0 0 0 2 3 (65621689407878) true).map Grid.toRows)
private def box12112_29_gram917_right : Option (Grid 12) := box12112_29_gram917_rightRows.map Grid.ofRows
private theorem box12112_29_gram917_right_eq : splitChild? row12112Orientation.signs box12112_29_gram917_run0 0 0 2 3 (65621689407878) true = box12112_29_gram917_right := by decide +kernel

private def box12112_29_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram917_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5b583b873b263b37293729172b362b5327132b980728572b3b873b263b063b372b36290627521728572b37563b263b372b362b062653271325132603292712130))).map Grid.toRows)
private def box12112_29_gram918_run0 : Option (Grid 12) := box12112_29_gram918_run0Rows.map Grid.ofRows
private theorem box12112_29_gram918_run0_eq : (box12112_29_gram917_left.bind (run row12112Orientation.signs 32 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5b583b873b263b37293729172b362b5327132b980728572b3b873b263b063b372b36290627521728572b37563b263b372b362b062653271325132603292712130)) = box12112_29_gram918_run0 := by decide +kernel

private def box12112_29_gram918_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram918_run0.bind (run row12112Orientation.signs 20 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5))).map Grid.toRows)
private def box12112_29_gram918_run32 : Option (Grid 12) := box12112_29_gram918_run32Rows.map Grid.ofRows
private theorem box12112_29_gram918_run32_eq : (box12112_29_gram918_run0.bind (run row12112Orientation.signs 20 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5)) = box12112_29_gram918_run32 := by decide +kernel

private theorem box12112_29_gram918_run : box12112_29_gram917_left.bind (run row12112Orientation.signs 52 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5b583b873b263b37293729172b362b5327132b980728572b3b873b263b063b372b36290627521728572b37563b263b372b362b062653271325132603292712130) = box12112_29_gram918_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5b583b873b263b37293729172b362b5327132b980728572b3b873b263b063b372b36290627521728572b37563b263b372b362b062653271325132603292712130 box12112_29_gram918_run0_eq (box12112_29_gram918_run32_eq)

def box12112_29_gram918 : Tree 12 := .close 52 0xb1a4a1949172a152b432b132713243214210a2b8a8b542a572b3b583b362439153b8a2b893b6a8b5b583b873b263b37293729172b362b5327132b980728572b3b873b263b063b372b36290627521728572b37563b263b372b362b062653271325132603292712130
private theorem box12112_29_gram918_checked : box12112_29_gram918.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram917_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram918_run (by decide +kernel)

private def box12112_29_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram917_right.bind (run row12112Orientation.signs 29 0xb873b263b372b362b032b263b372b362b263b372b362b263b372b263b372b3627285752171837263b063b0629062815281325132603292712130))).map Grid.toRows)
private def box12112_29_gram919_run0 : Option (Grid 12) := box12112_29_gram919_run0Rows.map Grid.ofRows
private theorem box12112_29_gram919_run0_eq : (box12112_29_gram917_right.bind (run row12112Orientation.signs 29 0xb873b263b372b362b032b263b372b362b263b372b362b263b372b263b372b3627285752171837263b063b0629062815281325132603292712130)) = box12112_29_gram919_run0 := by decide +kernel

private theorem box12112_29_gram919_run : box12112_29_gram917_right.bind (run row12112Orientation.signs 29 0xb873b263b372b362b032b263b372b362b263b372b362b263b372b263b372b3627285752171837263b063b0629062815281325132603292712130) = box12112_29_gram919_run0 :=
  box12112_29_gram919_run0_eq

private def box12112_29_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram919_run0 0 0 3 6 (103608754035414) false).map Grid.toRows)
private def box12112_29_gram919_left : Option (Grid 12) := box12112_29_gram919_leftRows.map Grid.ofRows
private theorem box12112_29_gram919_left_eq : splitChild? row12112Orientation.signs box12112_29_gram919_run0 0 0 3 6 (103608754035414) false = box12112_29_gram919_left := by decide +kernel

private def box12112_29_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram919_run0 0 0 3 6 (103608754035414) true).map Grid.toRows)
private def box12112_29_gram919_right : Option (Grid 12) := box12112_29_gram919_rightRows.map Grid.ofRows
private theorem box12112_29_gram919_right_eq : splitChild? row12112Orientation.signs box12112_29_gram919_run0 0 0 3 6 (103608754035414) true = box12112_29_gram919_right := by decide +kernel

private def box12112_29_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram919_left.bind (run row12112Orientation.signs 24 0x93b6b873b263b372b3624391b980b873b263b063b372b362b2637263b372a1947683b263726393629162906261326032))).map Grid.toRows)
private def box12112_29_gram920_run0 : Option (Grid 12) := box12112_29_gram920_run0Rows.map Grid.ofRows
private theorem box12112_29_gram920_run0_eq : (box12112_29_gram919_left.bind (run row12112Orientation.signs 24 0x93b6b873b263b372b3624391b980b873b263b063b372b362b2637263b372a1947683b263726393629162906261326032)) = box12112_29_gram920_run0 := by decide +kernel

private theorem box12112_29_gram920_run : box12112_29_gram919_left.bind (run row12112Orientation.signs 24 0x93b6b873b263b372b3624391b980b873b263b063b372b362b2637263b372a1947683b263726393629162906261326032) = box12112_29_gram920_run0 :=
  box12112_29_gram920_run0_eq

private def box12112_29_gram920_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram920_run0 0 0 2 8 (-130578416770590) false).map Grid.toRows)
private def box12112_29_gram920_left : Option (Grid 12) := box12112_29_gram920_leftRows.map Grid.ofRows
private theorem box12112_29_gram920_left_eq : splitChild? row12112Orientation.signs box12112_29_gram920_run0 0 0 2 8 (-130578416770590) false = box12112_29_gram920_left := by decide +kernel

private def box12112_29_gram920_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram920_run0 0 0 2 8 (-130578416770590) true).map Grid.toRows)
private def box12112_29_gram920_right : Option (Grid 12) := box12112_29_gram920_rightRows.map Grid.ofRows
private theorem box12112_29_gram920_right_eq : splitChild? row12112Orientation.signs box12112_29_gram920_run0 0 0 2 8 (-130578416770590) true = box12112_29_gram920_right := by decide +kernel

private def box12112_29_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram920_left.bind (run row12112Orientation.signs 32 0x6194917474b2b4327432643242b1b45143514251b541b521b42154ba51bab1a47483b2638453b582b372b172a152b4327132513243214210a2b8a8b572857283b873b2634253b5825382b372b36243914031))).map Grid.toRows)
private def box12112_29_gram921_run0 : Option (Grid 12) := box12112_29_gram921_run0Rows.map Grid.ofRows
private theorem box12112_29_gram921_run0_eq : (box12112_29_gram920_left.bind (run row12112Orientation.signs 32 0x6194917474b2b4327432643242b1b45143514251b541b521b42154ba51bab1a47483b2638453b582b372b172a152b4327132513243214210a2b8a8b572857283b873b2634253b5825382b372b36243914031)) = box12112_29_gram921_run0 := by decide +kernel

private def box12112_29_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram921_run0.bind (run row12112Orientation.signs 9 0x6194917474b2b4327432643242b1b4514351))).map Grid.toRows)
private def box12112_29_gram921_run32 : Option (Grid 12) := box12112_29_gram921_run32Rows.map Grid.ofRows
private theorem box12112_29_gram921_run32_eq : (box12112_29_gram921_run0.bind (run row12112Orientation.signs 9 0x6194917474b2b4327432643242b1b4514351)) = box12112_29_gram921_run32 := by decide +kernel

private theorem box12112_29_gram921_run : box12112_29_gram920_left.bind (run row12112Orientation.signs 41 0x6194917474b2b4327432643242b1b45143514251b541b521b42154ba51bab1a47483b2638453b582b372b172a152b4327132513243214210a2b8a8b572857283b873b2634253b5825382b372b36243914031) = box12112_29_gram921_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x6194917474b2b4327432643242b1b45143514251b541b521b42154ba51bab1a47483b2638453b582b372b172a152b4327132513243214210a2b8a8b572857283b873b2634253b5825382b372b36243914031 box12112_29_gram921_run0_eq (box12112_29_gram921_run32_eq)

def box12112_29_gram921 : Tree 12 := .close 41 0x6194917474b2b4327432643242b1b45143514251b541b521b42154ba51bab1a47483b2638453b582b372b172a152b4327132513243214210a2b8a8b572857283b873b2634253b5825382b372b36243914031
private theorem box12112_29_gram921_checked : box12112_29_gram921.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram920_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram921_run (by decide +kernel)

private def box12112_29_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram920_right.bind (run row12112Orientation.signs 17 0xb1a4a152b432b13243214210a2b8a8b542a5b873b263b3724031a2b8a8b57285b582))).map Grid.toRows)
private def box12112_29_gram922_run0 : Option (Grid 12) := box12112_29_gram922_run0Rows.map Grid.ofRows
private theorem box12112_29_gram922_run0_eq : (box12112_29_gram920_right.bind (run row12112Orientation.signs 17 0xb1a4a152b432b13243214210a2b8a8b542a5b873b263b3724031a2b8a8b57285b582)) = box12112_29_gram922_run0 := by decide +kernel

private theorem box12112_29_gram922_run : box12112_29_gram920_right.bind (run row12112Orientation.signs 17 0xb1a4a152b432b13243214210a2b8a8b542a5b873b263b3724031a2b8a8b57285b582) = box12112_29_gram922_run0 :=
  box12112_29_gram922_run0_eq

def box12112_29_gram922 : Tree 12 := .close 17 0xb1a4a152b432b13243214210a2b8a8b542a5b873b263b3724031a2b8a8b57285b582
private theorem box12112_29_gram922_checked : box12112_29_gram922.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram920_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram922_run (by decide +kernel)

def box12112_29_gram920 : Tree 12 := .split 24 0x93b6b873b263b372b3624391b980b873b263b063b372b362b2637263b372a1947683b263726393629162906261326032 2 8 (-130578416770590) box12112_29_gram921 box12112_29_gram922
private theorem box12112_29_gram920_checked : box12112_29_gram920.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram919_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram920_run box12112_29_gram920_left_eq box12112_29_gram920_right_eq box12112_29_gram921_checked box12112_29_gram922_checked

private def box12112_29_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram919_right.bind (run row12112Orientation.signs 32 0xb194b432b1324321b980421042a5b873b263b063b372b36290714031a2b8a8b5b583b873b563b263706376b2b372b36265327132439193b6538672b38673b263b372b3629162b06290627632653261326032b980))).map Grid.toRows)
private def box12112_29_gram923_run0 : Option (Grid 12) := box12112_29_gram923_run0Rows.map Grid.ofRows
private theorem box12112_29_gram923_run0_eq : (box12112_29_gram919_right.bind (run row12112Orientation.signs 32 0xb194b432b1324321b980421042a5b873b263b063b372b36290714031a2b8a8b5b583b873b563b263706376b2b372b36265327132439193b6538672b38673b263b372b3629162b06290627632653261326032b980)) = box12112_29_gram923_run0 := by decide +kernel

private def box12112_29_gram923_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram923_run0.bind (run row12112Orientation.signs 10 0xb194b432b1324321b980421042a5b873b263b063))).map Grid.toRows)
private def box12112_29_gram923_run32 : Option (Grid 12) := box12112_29_gram923_run32Rows.map Grid.ofRows
private theorem box12112_29_gram923_run32_eq : (box12112_29_gram923_run0.bind (run row12112Orientation.signs 10 0xb194b432b1324321b980421042a5b873b263b063)) = box12112_29_gram923_run32 := by decide +kernel

private theorem box12112_29_gram923_run : box12112_29_gram919_right.bind (run row12112Orientation.signs 42 0xb194b432b1324321b980421042a5b873b263b063b372b36290714031a2b8a8b5b583b873b563b263706376b2b372b36265327132439193b6538672b38673b263b372b3629162b06290627632653261326032b980) = box12112_29_gram923_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb194b432b1324321b980421042a5b873b263b063b372b36290714031a2b8a8b5b583b873b563b263706376b2b372b36265327132439193b6538672b38673b263b372b3629162b06290627632653261326032b980 box12112_29_gram923_run0_eq (box12112_29_gram923_run32_eq)

def box12112_29_gram923 : Tree 12 := .close 42 0xb194b432b1324321b980421042a5b873b263b063b372b36290714031a2b8a8b5b583b873b563b263706376b2b372b36265327132439193b6538672b38673b263b372b3629162b06290627632653261326032b980
private theorem box12112_29_gram923_checked : box12112_29_gram923.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram919_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram923_run (by decide +kernel)

def box12112_29_gram919 : Tree 12 := .split 29 0xb873b263b372b362b032b263b372b362b263b372b362b263b372b263b372b3627285752171837263b063b0629062815281325132603292712130 3 6 (103608754035414) box12112_29_gram920 box12112_29_gram923
private theorem box12112_29_gram919_checked : box12112_29_gram919.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram917_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram919_run box12112_29_gram919_left_eq box12112_29_gram919_right_eq box12112_29_gram920_checked box12112_29_gram923_checked

def box12112_29_gram917 : Tree 12 := .split 16 0xb263b372b263b372b362b263b372b263b372b362b263b372b263b372b2637285 2 3 (65621689407878) box12112_29_gram918 box12112_29_gram919
private theorem box12112_29_gram917_checked : box12112_29_gram917.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram911_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram917_run box12112_29_gram917_left_eq box12112_29_gram917_right_eq box12112_29_gram918_checked box12112_29_gram919_checked

def box12112_29_gram911 : Tree 12 := .split 7 0xb173756372637683516265326132 2 8 (-141828560338007) box12112_29_gram912 box12112_29_gram917
theorem box12112_29_gram911_checked : box12112_29_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram875_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram911_run box12112_29_gram911_left_eq box12112_29_gram911_right_eq box12112_29_gram912_checked box12112_29_gram917_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
