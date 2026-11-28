module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram867_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132))).map Grid.toRows)
private def box12112_28_gram903_run0 : Option (Grid 12) := box12112_28_gram903_run0Rows.map Grid.ofRows
private theorem box12112_28_gram903_run0_eq : (box12112_28_gram867_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132)) = box12112_28_gram903_run0 := by decide +kernel

private theorem box12112_28_gram903_run : box12112_28_gram867_right.bind (run row12112Orientation.signs 7 0xb173756372637683516265326132) = box12112_28_gram903_run0 :=
  box12112_28_gram903_run0_eq

private def box12112_28_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram903_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram903_left : Option (Grid 12) := box12112_28_gram903_leftRows.map Grid.ofRows
private theorem box12112_28_gram903_left_eq : splitChild? row12112Orientation.signs box12112_28_gram903_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram903_left := by decide +kernel

private def box12112_28_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram903_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram903_right : Option (Grid 12) := box12112_28_gram903_rightRows.map Grid.ofRows
private theorem box12112_28_gram903_right_eq : splitChild? row12112Orientation.signs box12112_28_gram903_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram903_right := by decide +kernel

private theorem box12112_28_gram904_run : box12112_28_gram903_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram903_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram903_left

private def box12112_28_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram903_left 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram904_left : Option (Grid 12) := box12112_28_gram904_leftRows.map Grid.ofRows
private theorem box12112_28_gram904_left_eq : splitChild? row12112Orientation.signs box12112_28_gram903_left 0 0 2 3 (65499201282187) false = box12112_28_gram904_left := by decide +kernel

private def box12112_28_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram903_left 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram904_right : Option (Grid 12) := box12112_28_gram904_rightRows.map Grid.ofRows
private theorem box12112_28_gram904_right_eq : splitChild? row12112Orientation.signs box12112_28_gram903_left 0 0 2 3 (65499201282187) true = box12112_28_gram904_right := by decide +kernel

private def box12112_28_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram904_left.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b362b263b372b362b263b372b36272858673b263b37292717521728572837183b263b06281528132513260322130))).map Grid.toRows)
private def box12112_28_gram905_run0 : Option (Grid 12) := box12112_28_gram905_run0Rows.map Grid.ofRows
private theorem box12112_28_gram905_run0_eq : (box12112_28_gram904_left.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b362b263b372b362b263b372b36272858673b263b37292717521728572837183b263b06281528132513260322130)) = box12112_28_gram905_run0 := by decide +kernel

private theorem box12112_28_gram905_run : box12112_28_gram904_left.bind (run row12112Orientation.signs 28 0xb263b372b362b263b372b362b263b372b362b263b372b36272858673b263b37292717521728572837183b263b06281528132513260322130) = box12112_28_gram905_run0 :=
  box12112_28_gram905_run0_eq

private def box12112_28_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram905_run0 0 0 3 6 (103288366973610) false).map Grid.toRows)
private def box12112_28_gram905_left : Option (Grid 12) := box12112_28_gram905_leftRows.map Grid.ofRows
private theorem box12112_28_gram905_left_eq : splitChild? row12112Orientation.signs box12112_28_gram905_run0 0 0 3 6 (103288366973610) false = box12112_28_gram905_left := by decide +kernel

private def box12112_28_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram905_run0 0 0 3 6 (103288366973610) true).map Grid.toRows)
private def box12112_28_gram905_right : Option (Grid 12) := box12112_28_gram905_rightRows.map Grid.ofRows
private theorem box12112_28_gram905_right_eq : splitChild? row12112Orientation.signs box12112_28_gram905_run0 0 0 3 6 (103288366973610) true = box12112_28_gram905_right := by decide +kernel

private def box12112_28_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram905_left.bind (run row12112Orientation.signs 32 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6a8b5b873b563b263b372b3628062a152b132b980421053b8a2b8a8b57285a194b8738673b5637563b263b06376b2b372b3629162906280627632653261326032))).map Grid.toRows)
private def box12112_28_gram906_run0 : Option (Grid 12) := box12112_28_gram906_run0Rows.map Grid.ofRows
private theorem box12112_28_gram906_run0_eq : (box12112_28_gram905_left.bind (run row12112Orientation.signs 32 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6a8b5b873b563b263b372b3628062a152b132b980421053b8a2b8a8b57285a194b8738673b5637563b263b06376b2b372b3629162906280627632653261326032)) = box12112_28_gram906_run0 := by decide +kernel

private def box12112_28_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram906_run0.bind (run row12112Orientation.signs 22 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6))).map Grid.toRows)
private def box12112_28_gram906_run32 : Option (Grid 12) := box12112_28_gram906_run32Rows.map Grid.ofRows
private theorem box12112_28_gram906_run32_eq : (box12112_28_gram906_run0.bind (run row12112Orientation.signs 22 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6)) = box12112_28_gram906_run32 := by decide +kernel

private theorem box12112_28_gram906_run : box12112_28_gram905_left.bind (run row12112Orientation.signs 54 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6a8b5b873b563b263b372b3628062a152b132b980421053b8a2b8a8b57285a194b8738673b5637563b263b06376b2b372b3629162906280627632653261326032) = box12112_28_gram906_run32 :=
  run_from_eq row12112Orientation.signs 32 22 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6a8b5b873b563b263b372b3628062a152b132b980421053b8a2b8a8b57285a194b8738673b5637563b263b06376b2b372b3629162906280627632653261326032 box12112_28_gram906_run0_eq (box12112_28_gram906_run32_eq)

def box12112_28_gram906 : Tree 12 := .close 54 0xb194b432b132435142514321b98054ba51bab563b063b372a1526532b432b1324391425151ba53b8a2b893b6a8b5b873b563b263b372b3628062a152b132b980421053b8a2b8a8b57285a194b8738673b5637563b263b06376b2b372b3629162906280627632653261326032
private theorem box12112_28_gram906_checked : box12112_28_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram905_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram906_run (by decide +kernel)

private def box12112_28_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram905_right.bind (run row12112Orientation.signs 14 0x32b6b285b583b873b372b362728582b37563b26376b2b372b3626532))).map Grid.toRows)
private def box12112_28_gram907_run0 : Option (Grid 12) := box12112_28_gram907_run0Rows.map Grid.ofRows
private theorem box12112_28_gram907_run0_eq : (box12112_28_gram905_right.bind (run row12112Orientation.signs 14 0x32b6b285b583b873b372b362728582b37563b26376b2b372b3626532)) = box12112_28_gram907_run0 := by decide +kernel

private theorem box12112_28_gram907_run : box12112_28_gram905_right.bind (run row12112Orientation.signs 14 0x32b6b285b583b873b372b362728582b37563b26376b2b372b3626532) = box12112_28_gram907_run0 :=
  box12112_28_gram907_run0_eq

def box12112_28_gram907 : Tree 12 := .close 14 0x32b6b285b583b873b372b362728582b37563b26376b2b372b3626532
private theorem box12112_28_gram907_checked : box12112_28_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram905_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram907_run (by decide +kernel)

def box12112_28_gram905 : Tree 12 := .split 28 0xb263b372b362b263b372b362b263b372b362b263b372b36272858673b263b37292717521728572837183b263b06281528132513260322130 3 6 (103288366973610) box12112_28_gram906 box12112_28_gram907
private theorem box12112_28_gram905_checked : box12112_28_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram904_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram905_run box12112_28_gram905_left_eq box12112_28_gram905_right_eq box12112_28_gram906_checked box12112_28_gram907_checked

private def box12112_28_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram904_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram908_run0 : Option (Grid 12) := box12112_28_gram908_run0Rows.map Grid.ofRows
private theorem box12112_28_gram908_run0_eq : (box12112_28_gram904_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram908_run0 := by decide +kernel

private theorem box12112_28_gram908_run : box12112_28_gram904_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram908_run0 :=
  box12112_28_gram908_run0_eq

def box12112_28_gram908 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram908_checked : box12112_28_gram908.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram904_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram908_run (by decide +kernel)

def box12112_28_gram904 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram905 box12112_28_gram908
private theorem box12112_28_gram904_checked : box12112_28_gram904.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram903_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram904_run box12112_28_gram904_left_eq box12112_28_gram904_right_eq box12112_28_gram905_checked box12112_28_gram908_checked

private def box12112_28_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram903_right.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b2637285))).map Grid.toRows)
private def box12112_28_gram909_run0 : Option (Grid 12) := box12112_28_gram909_run0Rows.map Grid.ofRows
private theorem box12112_28_gram909_run0_eq : (box12112_28_gram903_right.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b2637285)) = box12112_28_gram909_run0 := by decide +kernel

private theorem box12112_28_gram909_run : box12112_28_gram903_right.bind (run row12112Orientation.signs 15 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b2637285) = box12112_28_gram909_run0 :=
  box12112_28_gram909_run0_eq

private def box12112_28_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram909_run0 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram909_left : Option (Grid 12) := box12112_28_gram909_leftRows.map Grid.ofRows
private theorem box12112_28_gram909_left_eq : splitChild? row12112Orientation.signs box12112_28_gram909_run0 0 0 2 3 (65499201282187) false = box12112_28_gram909_left := by decide +kernel

private def box12112_28_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram909_run0 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram909_right : Option (Grid 12) := box12112_28_gram909_rightRows.map Grid.ofRows
private theorem box12112_28_gram909_right_eq : splitChild? row12112Orientation.signs box12112_28_gram909_run0 0 0 2 3 (65499201282187) true = box12112_28_gram909_right := by decide +kernel

private def box12112_28_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram909_left.bind (run row12112Orientation.signs 32 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263b372b362b53271324391b980728572b3b873b263b063b3729372b3627521728572b37563b263b372b36293629162b06290626532713261325132603292712130))).map Grid.toRows)
private def box12112_28_gram910_run0 : Option (Grid 12) := box12112_28_gram910_run0Rows.map Grid.ofRows
private theorem box12112_28_gram910_run0_eq : (box12112_28_gram909_left.bind (run row12112Orientation.signs 32 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263b372b362b53271324391b980728572b3b873b263b063b3729372b3627521728572b37563b263b372b36293629162b06290626532713261325132603292712130)) = box12112_28_gram910_run0 := by decide +kernel

private def box12112_28_gram910_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram910_run0.bind (run row12112Orientation.signs 32 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263))).map Grid.toRows)
private def box12112_28_gram910_run32 : Option (Grid 12) := box12112_28_gram910_run32Rows.map Grid.ofRows
private theorem box12112_28_gram910_run32_eq : (box12112_28_gram910_run0.bind (run row12112Orientation.signs 32 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263)) = box12112_28_gram910_run32 := by decide +kernel

private def box12112_28_gram910_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram910_run32.bind (run row12112Orientation.signs 8 0xb194b432b13242514321b980421051ba))).map Grid.toRows)
private def box12112_28_gram910_run64 : Option (Grid 12) := box12112_28_gram910_run64Rows.map Grid.ofRows
private theorem box12112_28_gram910_run64_eq : (box12112_28_gram910_run32.bind (run row12112Orientation.signs 8 0xb194b432b13242514321b980421051ba)) = box12112_28_gram910_run64 := by decide +kernel

private theorem box12112_28_gram910_run : box12112_28_gram909_left.bind (run row12112Orientation.signs 72 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263b372b362b53271324391b980728572b3b873b263b063b3729372b3627521728572b37563b263b372b36293629162b06290626532713261325132603292712130) = box12112_28_gram910_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263b372b362b53271324391b980728572b3b873b263b063b3729372b3627521728572b37563b263b372b36293629162b06290626532713261325132603292712130 box12112_28_gram910_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263 box12112_28_gram910_run32_eq (box12112_28_gram910_run64_eq))

def box12112_28_gram910 : Tree 12 := .close 72 0xb194b432b13242514321b980421051ba549642a591a4a19480b39583b1838173b263b372937291728172b3629062a152b5326532b13271325132b0329271403153b8a2b893b6a8b572b3b583b873b263b372b362b53271324391b980728572b3b873b263b063b3729372b3627521728572b37563b263b372b36293629162b06290626532713261325132603292712130
private theorem box12112_28_gram910_checked : box12112_28_gram910.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram909_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram910_run (by decide +kernel)

private def box12112_28_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram909_right.bind (run row12112Orientation.signs 30 0xb873b263b372b263b372b362b032b263b372b263b37272859071752142107183b2637263b06370634253b362b0629062815281325132603292712130))).map Grid.toRows)
private def box12112_28_gram911_run0 : Option (Grid 12) := box12112_28_gram911_run0Rows.map Grid.ofRows
private theorem box12112_28_gram911_run0_eq : (box12112_28_gram909_right.bind (run row12112Orientation.signs 30 0xb873b263b372b263b372b362b032b263b372b263b37272859071752142107183b2637263b06370634253b362b0629062815281325132603292712130)) = box12112_28_gram911_run0 := by decide +kernel

private theorem box12112_28_gram911_run : box12112_28_gram909_right.bind (run row12112Orientation.signs 30 0xb873b263b372b263b372b362b032b263b372b263b37272859071752142107183b2637263b06370634253b362b0629062815281325132603292712130) = box12112_28_gram911_run0 :=
  box12112_28_gram911_run0_eq

private def box12112_28_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram911_run0 0 0 3 6 (103288366973610) false).map Grid.toRows)
private def box12112_28_gram911_left : Option (Grid 12) := box12112_28_gram911_leftRows.map Grid.ofRows
private theorem box12112_28_gram911_left_eq : splitChild? row12112Orientation.signs box12112_28_gram911_run0 0 0 3 6 (103288366973610) false = box12112_28_gram911_left := by decide +kernel

private def box12112_28_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram911_run0 0 0 3 6 (103288366973610) true).map Grid.toRows)
private def box12112_28_gram911_right : Option (Grid 12) := box12112_28_gram911_rightRows.map Grid.ofRows
private theorem box12112_28_gram911_right_eq : splitChild? row12112Orientation.signs box12112_28_gram911_run0 0 0 3 6 (103288366973610) true = box12112_28_gram911_right := by decide +kernel

private def box12112_28_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram911_left.bind (run row12112Orientation.signs 32 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b3624391403193b6b263b372b362936243919271b980b873b2637263b372b362a1947683b263726393629162906265326132b0326032))).map Grid.toRows)
private def box12112_28_gram912_run0 : Option (Grid 12) := box12112_28_gram912_run0Rows.map Grid.ofRows
private theorem box12112_28_gram912_run0_eq : (box12112_28_gram911_left.bind (run row12112Orientation.signs 32 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b3624391403193b6b263b372b362936243919271b980b873b2637263b372b362a1947683b263726393629162906265326132b0326032)) = box12112_28_gram912_run0 := by decide +kernel

private def box12112_28_gram912_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram912_run0.bind (run row12112Orientation.signs 16 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8))).map Grid.toRows)
private def box12112_28_gram912_run32 : Option (Grid 12) := box12112_28_gram912_run32Rows.map Grid.ofRows
private theorem box12112_28_gram912_run32_eq : (box12112_28_gram912_run0.bind (run row12112Orientation.signs 16 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8)) = box12112_28_gram912_run32 := by decide +kernel

private theorem box12112_28_gram912_run : box12112_28_gram911_left.bind (run row12112Orientation.signs 48 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b3624391403193b6b263b372b362936243919271b980b873b2637263b372b362a1947683b263726393629162906265326132b0326032) = box12112_28_gram912_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b3624391403193b6b263b372b362936243919271b980b873b2637263b372b362a1947683b263726393629162906265326132b0326032 box12112_28_gram912_run0_eq (box12112_28_gram912_run32_eq)

def box12112_28_gram912 : Tree 12 := .close 48 0xb231b1a4a152b432a2b142b14351425154bab1a4a152b432b13243214210a2b8a8b5b873b563b263b372b3624391403193b6b263b372b362936243919271b980b873b2637263b372b362a1947683b263726393629162906265326132b0326032
private theorem box12112_28_gram912_checked : box12112_28_gram912.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram911_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram912_run (by decide +kernel)

private def box12112_28_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram911_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b263b372b3624391a2b893b6a8b5a194b873b563b2637263b372b362916265326132b980))).map Grid.toRows)
private def box12112_28_gram913_run0 : Option (Grid 12) := box12112_28_gram913_run0Rows.map Grid.ofRows
private theorem box12112_28_gram913_run0_eq : (box12112_28_gram911_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b263b372b3624391a2b893b6a8b5a194b873b563b2637263b372b362916265326132b980)) = box12112_28_gram913_run0 := by decide +kernel

private theorem box12112_28_gram913_run : box12112_28_gram911_right.bind (run row12112Orientation.signs 28 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b263b372b3624391a2b893b6a8b5a194b873b563b2637263b372b362916265326132b980) = box12112_28_gram913_run0 :=
  box12112_28_gram913_run0_eq

def box12112_28_gram913 : Tree 12 := .close 28 0xb1a4a152b432b1324321a2b8a8b542a5b583b873b263b372b3624391a2b893b6a8b5a194b873b563b2637263b372b362916265326132b980
private theorem box12112_28_gram913_checked : box12112_28_gram913.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram911_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram913_run (by decide +kernel)

def box12112_28_gram911 : Tree 12 := .split 30 0xb873b263b372b263b372b362b032b263b372b263b37272859071752142107183b2637263b06370634253b362b0629062815281325132603292712130 3 6 (103288366973610) box12112_28_gram912 box12112_28_gram913
private theorem box12112_28_gram911_checked : box12112_28_gram911.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram909_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram911_run box12112_28_gram911_left_eq box12112_28_gram911_right_eq box12112_28_gram912_checked box12112_28_gram913_checked

def box12112_28_gram909 : Tree 12 := .split 15 0xb263b372b362b263b372b362b263b372b362b263b372b263b372b2637285 2 3 (65499201282187) box12112_28_gram910 box12112_28_gram911
private theorem box12112_28_gram909_checked : box12112_28_gram909.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram903_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram909_run box12112_28_gram909_left_eq box12112_28_gram909_right_eq box12112_28_gram910_checked box12112_28_gram911_checked

def box12112_28_gram903 : Tree 12 := .split 7 0xb173756372637683516265326132 2 8 (-141507325715166) box12112_28_gram904 box12112_28_gram909
theorem box12112_28_gram903_checked : box12112_28_gram903.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram867_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram903_run box12112_28_gram903_left_eq box12112_28_gram903_right_eq box12112_28_gram904_checked box12112_28_gram909_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
