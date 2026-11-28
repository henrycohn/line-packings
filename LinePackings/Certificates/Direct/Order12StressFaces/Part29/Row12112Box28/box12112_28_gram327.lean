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
private def box12112_28_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram211_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_28_gram327_run0 : Option (Grid 12) := box12112_28_gram327_run0Rows.map Grid.ofRows
private theorem box12112_28_gram327_run0_eq : (box12112_28_gram211_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_28_gram327_run0 := by decide +kernel

private theorem box12112_28_gram327_run : box12112_28_gram211_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_28_gram327_run0 :=
  box12112_28_gram327_run0_eq

private def box12112_28_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram327_run0 0 0 3 6 (-2567969841817) false).map Grid.toRows)
private def box12112_28_gram327_left : Option (Grid 12) := box12112_28_gram327_leftRows.map Grid.ofRows
private theorem box12112_28_gram327_left_eq : splitChild? row12112Orientation.signs box12112_28_gram327_run0 0 0 3 6 (-2567969841817) false = box12112_28_gram327_left := by decide +kernel

private def box12112_28_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram327_run0 0 0 3 6 (-2567969841817) true).map Grid.toRows)
private def box12112_28_gram327_right : Option (Grid 12) := box12112_28_gram327_rightRows.map Grid.ofRows
private theorem box12112_28_gram327_right_eq : splitChild? row12112Orientation.signs box12112_28_gram327_run0 0 0 3 6 (-2567969841817) true = box12112_28_gram327_right := by decide +kernel

private def box12112_28_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram327_left.bind (run row12112Orientation.signs 9 0x936251329271867372635163516265326132))).map Grid.toRows)
private def box12112_28_gram328_run0 : Option (Grid 12) := box12112_28_gram328_run0Rows.map Grid.ofRows
private theorem box12112_28_gram328_run0_eq : (box12112_28_gram327_left.bind (run row12112Orientation.signs 9 0x936251329271867372635163516265326132)) = box12112_28_gram328_run0 := by decide +kernel

private theorem box12112_28_gram328_run : box12112_28_gram327_left.bind (run row12112Orientation.signs 9 0x936251329271867372635163516265326132) = box12112_28_gram328_run0 :=
  box12112_28_gram328_run0_eq

private def box12112_28_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram328_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram328_left : Option (Grid 12) := box12112_28_gram328_leftRows.map Grid.ofRows
private theorem box12112_28_gram328_left_eq : splitChild? row12112Orientation.signs box12112_28_gram328_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram328_left := by decide +kernel

private def box12112_28_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram328_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram328_right : Option (Grid 12) := box12112_28_gram328_rightRows.map Grid.ofRows
private theorem box12112_28_gram328_right_eq : splitChild? row12112Orientation.signs box12112_28_gram328_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram328_right := by decide +kernel

private def box12112_28_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram328_left.bind (run row12112Orientation.signs 11 0x32988296936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_28_gram329_run0 : Option (Grid 12) := box12112_28_gram329_run0Rows.map Grid.ofRows
private theorem box12112_28_gram329_run0_eq : (box12112_28_gram328_left.bind (run row12112Orientation.signs 11 0x32988296936292719286728391837183815286328132)) = box12112_28_gram329_run0 := by decide +kernel

private theorem box12112_28_gram329_run : box12112_28_gram328_left.bind (run row12112Orientation.signs 11 0x32988296936292719286728391837183815286328132) = box12112_28_gram329_run0 :=
  box12112_28_gram329_run0_eq

def box12112_28_gram329 : Tree 12 := .close 11 0x32988296936292719286728391837183815286328132
private theorem box12112_28_gram329_checked : box12112_28_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram328_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram329_run (by decide +kernel)

private theorem box12112_28_gram330_run : box12112_28_gram328_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram328_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram328_right

private def box12112_28_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram328_right 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram330_left : Option (Grid 12) := box12112_28_gram330_leftRows.map Grid.ofRows
private theorem box12112_28_gram330_left_eq : splitChild? row12112Orientation.signs box12112_28_gram328_right 0 0 2 3 (65499201282187) false = box12112_28_gram330_left := by decide +kernel

private def box12112_28_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram328_right 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram330_right : Option (Grid 12) := box12112_28_gram330_rightRows.map Grid.ofRows
private theorem box12112_28_gram330_right_eq : splitChild? row12112Orientation.signs box12112_28_gram328_right 0 0 2 3 (65499201282187) true = box12112_28_gram330_right := by decide +kernel

private def box12112_28_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram330_left.bind (run row12112Orientation.signs 6 0x752172835063513260322130))).map Grid.toRows)
private def box12112_28_gram331_run0 : Option (Grid 12) := box12112_28_gram331_run0Rows.map Grid.ofRows
private theorem box12112_28_gram331_run0_eq : (box12112_28_gram330_left.bind (run row12112Orientation.signs 6 0x752172835063513260322130)) = box12112_28_gram331_run0 := by decide +kernel

private theorem box12112_28_gram331_run : box12112_28_gram330_left.bind (run row12112Orientation.signs 6 0x752172835063513260322130) = box12112_28_gram331_run0 :=
  box12112_28_gram331_run0_eq

private def box12112_28_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram331_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram331_left : Option (Grid 12) := box12112_28_gram331_leftRows.map Grid.ofRows
private theorem box12112_28_gram331_left_eq : splitChild? row12112Orientation.signs box12112_28_gram331_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram331_left := by decide +kernel

private def box12112_28_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram331_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram331_right : Option (Grid 12) := box12112_28_gram331_rightRows.map Grid.ofRows
private theorem box12112_28_gram331_right_eq : splitChild? row12112Orientation.signs box12112_28_gram331_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram331_right := by decide +kernel

private def box12112_28_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram331_left.bind (run row12112Orientation.signs 5 0x86737263936261326032))).map Grid.toRows)
private def box12112_28_gram332_run0 : Option (Grid 12) := box12112_28_gram332_run0Rows.map Grid.ofRows
private theorem box12112_28_gram332_run0_eq : (box12112_28_gram331_left.bind (run row12112Orientation.signs 5 0x86737263936261326032)) = box12112_28_gram332_run0 := by decide +kernel

private theorem box12112_28_gram332_run : box12112_28_gram331_left.bind (run row12112Orientation.signs 5 0x86737263936261326032) = box12112_28_gram332_run0 :=
  box12112_28_gram332_run0_eq

private def box12112_28_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram332_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram332_left : Option (Grid 12) := box12112_28_gram332_leftRows.map Grid.ofRows
private theorem box12112_28_gram332_left_eq : splitChild? row12112Orientation.signs box12112_28_gram332_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram332_left := by decide +kernel

private def box12112_28_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram332_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram332_right : Option (Grid 12) := box12112_28_gram332_rightRows.map Grid.ofRows
private theorem box12112_28_gram332_right_eq : splitChild? row12112Orientation.signs box12112_28_gram332_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram332_right := by decide +kernel

private def box12112_28_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram332_left.bind (run row12112Orientation.signs 15 0x631061988196819391838692936292719286728391837183815286328132))).map Grid.toRows)
private def box12112_28_gram333_run0 : Option (Grid 12) := box12112_28_gram333_run0Rows.map Grid.ofRows
private theorem box12112_28_gram333_run0_eq : (box12112_28_gram332_left.bind (run row12112Orientation.signs 15 0x631061988196819391838692936292719286728391837183815286328132)) = box12112_28_gram333_run0 := by decide +kernel

private theorem box12112_28_gram333_run : box12112_28_gram332_left.bind (run row12112Orientation.signs 15 0x631061988196819391838692936292719286728391837183815286328132) = box12112_28_gram333_run0 :=
  box12112_28_gram333_run0_eq

def box12112_28_gram333 : Tree 12 := .close 15 0x631061988196819391838692936292719286728391837183815286328132
private theorem box12112_28_gram333_checked : box12112_28_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram332_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram333_run (by decide +kernel)

private def box12112_28_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram332_right.bind (run row12112Orientation.signs 32 0x6194648186906480849140819071403186909065918380639582658293628491439192719071869092869065918395826582936286909286806390718690906591838063958295629362927190719183936290628132928681638632927186737632653271327032503272839183538250828132))).map Grid.toRows)
private def box12112_28_gram334_run0 : Option (Grid 12) := box12112_28_gram334_run0Rows.map Grid.ofRows
private theorem box12112_28_gram334_run0_eq : (box12112_28_gram332_right.bind (run row12112Orientation.signs 32 0x6194648186906480849140819071403186909065918380639582658293628491439192719071869092869065918395826582936286909286806390718690906591838063958295629362927190719183936290628132928681638632927186737632653271327032503272839183538250828132)) = box12112_28_gram334_run0 := by decide +kernel

private def box12112_28_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram334_run0.bind (run row12112Orientation.signs 26 0x61946481869064808491408190714031869090659183806395826582936284914391927190718690928690659183958265829362))).map Grid.toRows)
private def box12112_28_gram334_run32 : Option (Grid 12) := box12112_28_gram334_run32Rows.map Grid.ofRows
private theorem box12112_28_gram334_run32_eq : (box12112_28_gram334_run0.bind (run row12112Orientation.signs 26 0x61946481869064808491408190714031869090659183806395826582936284914391927190718690928690659183958265829362)) = box12112_28_gram334_run32 := by decide +kernel

private theorem box12112_28_gram334_run : box12112_28_gram332_right.bind (run row12112Orientation.signs 58 0x6194648186906480849140819071403186909065918380639582658293628491439192719071869092869065918395826582936286909286806390718690906591838063958295629362927190719183936290628132928681638632927186737632653271327032503272839183538250828132) = box12112_28_gram334_run32 :=
  run_from_eq row12112Orientation.signs 32 26 0x6194648186906480849140819071403186909065918380639582658293628491439192719071869092869065918395826582936286909286806390718690906591838063958295629362927190719183936290628132928681638632927186737632653271327032503272839183538250828132 box12112_28_gram334_run0_eq (box12112_28_gram334_run32_eq)

def box12112_28_gram334 : Tree 12 := .close 58 0x6194648186906480849140819071403186909065918380639582658293628491439192719071869092869065918395826582936286909286806390718690906591838063958295629362927190719183936290628132928681638632927186737632653271327032503272839183538250828132
private theorem box12112_28_gram334_checked : box12112_28_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram332_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram334_run (by decide +kernel)

def box12112_28_gram332 : Tree 12 := .split 5 0x86737263936261326032 2 8 (-130234429369521) box12112_28_gram333 box12112_28_gram334
private theorem box12112_28_gram332_checked : box12112_28_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram331_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram332_run box12112_28_gram332_left_eq box12112_28_gram332_right_eq box12112_28_gram333_checked box12112_28_gram334_checked

private def box12112_28_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram331_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_28_gram335_run0 : Option (Grid 12) := box12112_28_gram335_run0Rows.map Grid.ofRows
private theorem box12112_28_gram335_run0_eq : (box12112_28_gram331_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_28_gram335_run0 := by decide +kernel

private theorem box12112_28_gram335_run : box12112_28_gram331_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_28_gram335_run0 :=
  box12112_28_gram335_run0_eq

private def box12112_28_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram335_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram335_left : Option (Grid 12) := box12112_28_gram335_leftRows.map Grid.ofRows
private theorem box12112_28_gram335_left_eq : splitChild? row12112Orientation.signs box12112_28_gram335_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram335_left := by decide +kernel

private def box12112_28_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram335_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram335_right : Option (Grid 12) := box12112_28_gram335_rightRows.map Grid.ofRows
private theorem box12112_28_gram335_right_eq : splitChild? row12112Orientation.signs box12112_28_gram335_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram335_right := by decide +kernel

private def box12112_28_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram335_left.bind (run row12112Orientation.signs 11 0x91839071936290627032927192867283918386328132))).map Grid.toRows)
private def box12112_28_gram336_run0 : Option (Grid 12) := box12112_28_gram336_run0Rows.map Grid.ofRows
private theorem box12112_28_gram336_run0_eq : (box12112_28_gram335_left.bind (run row12112Orientation.signs 11 0x91839071936290627032927192867283918386328132)) = box12112_28_gram336_run0 := by decide +kernel

private theorem box12112_28_gram336_run : box12112_28_gram335_left.bind (run row12112Orientation.signs 11 0x91839071936290627032927192867283918386328132) = box12112_28_gram336_run0 :=
  box12112_28_gram336_run0_eq

private def box12112_28_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram336_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram336_left : Option (Grid 12) := box12112_28_gram336_leftRows.map Grid.ofRows
private theorem box12112_28_gram336_left_eq : splitChild? row12112Orientation.signs box12112_28_gram336_run0 0 0 2 3 (59379061444941) false = box12112_28_gram336_left := by decide +kernel

private def box12112_28_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram336_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram336_right : Option (Grid 12) := box12112_28_gram336_rightRows.map Grid.ofRows
private theorem box12112_28_gram336_right_eq : splitChild? row12112Orientation.signs box12112_28_gram336_run0 0 0 2 3 (59379061444941) true = box12112_28_gram336_right := by decide +kernel

private def box12112_28_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram336_left.bind (run row12112Orientation.signs 26 0x86418690619881969086849190718690819691837063936290628652815280528632763265328132613251326032503292712130))).map Grid.toRows)
private def box12112_28_gram337_run0 : Option (Grid 12) := box12112_28_gram337_run0Rows.map Grid.ofRows
private theorem box12112_28_gram337_run0_eq : (box12112_28_gram336_left.bind (run row12112Orientation.signs 26 0x86418690619881969086849190718690819691837063936290628652815280528632763265328132613251326032503292712130)) = box12112_28_gram337_run0 := by decide +kernel

private theorem box12112_28_gram337_run : box12112_28_gram336_left.bind (run row12112Orientation.signs 26 0x86418690619881969086849190718690819691837063936290628652815280528632763265328132613251326032503292712130) = box12112_28_gram337_run0 :=
  box12112_28_gram337_run0_eq

def box12112_28_gram337 : Tree 12 := .close 26 0x86418690619881969086849190718690819691837063936290628652815280528632763265328132613251326032503292712130
private theorem box12112_28_gram337_checked : box12112_28_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram336_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram337_run (by decide +kernel)

private def box12112_28_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram336_right.bind (run row12112Orientation.signs 7 0x8196918381528632813261322130))).map Grid.toRows)
private def box12112_28_gram338_run0 : Option (Grid 12) := box12112_28_gram338_run0Rows.map Grid.ofRows
private theorem box12112_28_gram338_run0_eq : (box12112_28_gram336_right.bind (run row12112Orientation.signs 7 0x8196918381528632813261322130)) = box12112_28_gram338_run0 := by decide +kernel

private theorem box12112_28_gram338_run : box12112_28_gram336_right.bind (run row12112Orientation.signs 7 0x8196918381528632813261322130) = box12112_28_gram338_run0 :=
  box12112_28_gram338_run0_eq

def box12112_28_gram338 : Tree 12 := .close 7 0x8196918381528632813261322130
private theorem box12112_28_gram338_checked : box12112_28_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram336_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram338_run (by decide +kernel)

def box12112_28_gram336 : Tree 12 := .split 11 0x91839071936290627032927192867283918386328132 2 3 (59379061444941) box12112_28_gram337 box12112_28_gram338
private theorem box12112_28_gram336_checked : box12112_28_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram335_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram336_run box12112_28_gram336_left_eq box12112_28_gram336_right_eq box12112_28_gram337_checked box12112_28_gram338_checked

private def box12112_28_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram335_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3729286b2638632b3768673817376327132b16572837285))).map Grid.toRows)
private def box12112_28_gram339_run0 : Option (Grid 12) := box12112_28_gram339_run0Rows.map Grid.ofRows
private theorem box12112_28_gram339_run0_eq : (box12112_28_gram335_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3729286b2638632b3768673817376327132b16572837285)) = box12112_28_gram339_run0 := by decide +kernel

private theorem box12112_28_gram339_run : box12112_28_gram335_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b3729286b2638632b3768673817376327132b16572837285) = box12112_28_gram339_run0 :=
  box12112_28_gram339_run0_eq

private def box12112_28_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram339_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram339_left : Option (Grid 12) := box12112_28_gram339_leftRows.map Grid.ofRows
private theorem box12112_28_gram339_left_eq : splitChild? row12112Orientation.signs box12112_28_gram339_run0 0 0 2 3 (59379061444941) false = box12112_28_gram339_left := by decide +kernel

private def box12112_28_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram339_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram339_right : Option (Grid 12) := box12112_28_gram339_rightRows.map Grid.ofRows
private theorem box12112_28_gram339_right_eq : splitChild? row12112Orientation.signs box12112_28_gram339_run0 0 0 2 3 (59379061444941) true = box12112_28_gram339_right := by decide +kernel

private def box12112_28_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram339_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b263658253825182b37293628632813292712130))).map Grid.toRows)
private def box12112_28_gram340_run0 : Option (Grid 12) := box12112_28_gram340_run0Rows.map Grid.ofRows
private theorem box12112_28_gram340_run0_eq : (box12112_28_gram339_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b263658253825182b37293628632813292712130)) = box12112_28_gram340_run0 := by decide +kernel

private theorem box12112_28_gram340_run : box12112_28_gram339_left.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b563b263658253825182b37293628632813292712130) = box12112_28_gram340_run0 :=
  box12112_28_gram340_run0_eq

def box12112_28_gram340 : Tree 12 := .close 16 0x21b7b1a5a19472839183b563b263658253825182b37293628632813292712130
private theorem box12112_28_gram340_checked : box12112_28_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram340_run (by decide +kernel)

private def box12112_28_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram339_right.bind (run row12112Orientation.signs 27 0xb1a5a194b563a9825182b372b1726532713272819271a2518196a19472839183b26353825182b3729362863281326132513292712130))).map Grid.toRows)
private def box12112_28_gram341_run0 : Option (Grid 12) := box12112_28_gram341_run0Rows.map Grid.ofRows
private theorem box12112_28_gram341_run0_eq : (box12112_28_gram339_right.bind (run row12112Orientation.signs 27 0xb1a5a194b563a9825182b372b1726532713272819271a2518196a19472839183b26353825182b3729362863281326132513292712130)) = box12112_28_gram341_run0 := by decide +kernel

private theorem box12112_28_gram341_run : box12112_28_gram339_right.bind (run row12112Orientation.signs 27 0xb1a5a194b563a9825182b372b1726532713272819271a2518196a19472839183b26353825182b3729362863281326132513292712130) = box12112_28_gram341_run0 :=
  box12112_28_gram341_run0_eq

def box12112_28_gram341 : Tree 12 := .close 27 0xb1a5a194b563a9825182b372b1726532713272819271a2518196a19472839183b26353825182b3729362863281326132513292712130
private theorem box12112_28_gram341_checked : box12112_28_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram341_run (by decide +kernel)

def box12112_28_gram339 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b3729286b2638632b3768673817376327132b16572837285 2 3 (59379061444941) box12112_28_gram340 box12112_28_gram341
private theorem box12112_28_gram339_checked : box12112_28_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram335_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram339_run box12112_28_gram339_left_eq box12112_28_gram339_right_eq box12112_28_gram340_checked box12112_28_gram341_checked

def box12112_28_gram335 : Tree 12 := .split 1 0x8673 2 8 (-130234429369521) box12112_28_gram336 box12112_28_gram339
private theorem box12112_28_gram335_checked : box12112_28_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram335_run box12112_28_gram335_left_eq box12112_28_gram335_right_eq box12112_28_gram336_checked box12112_28_gram339_checked

def box12112_28_gram331 : Tree 12 := .split 6 0x752172835063513260322130 3 6 (-14329785043531) box12112_28_gram332 box12112_28_gram335
private theorem box12112_28_gram331_checked : box12112_28_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram330_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram331_run box12112_28_gram331_left_eq box12112_28_gram331_right_eq box12112_28_gram332_checked box12112_28_gram335_checked

private def box12112_28_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram330_right.bind (run row12112Orientation.signs 14 0x92717285752176327283918371839362815286328132513292712130))).map Grid.toRows)
private def box12112_28_gram342_run0 : Option (Grid 12) := box12112_28_gram342_run0Rows.map Grid.ofRows
private theorem box12112_28_gram342_run0_eq : (box12112_28_gram330_right.bind (run row12112Orientation.signs 14 0x92717285752176327283918371839362815286328132513292712130)) = box12112_28_gram342_run0 := by decide +kernel

private theorem box12112_28_gram342_run : box12112_28_gram330_right.bind (run row12112Orientation.signs 14 0x92717285752176327283918371839362815286328132513292712130) = box12112_28_gram342_run0 :=
  box12112_28_gram342_run0_eq

private def box12112_28_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram342_run0 0 0 3 6 (-14329785043531) false).map Grid.toRows)
private def box12112_28_gram342_left : Option (Grid 12) := box12112_28_gram342_leftRows.map Grid.ofRows
private theorem box12112_28_gram342_left_eq : splitChild? row12112Orientation.signs box12112_28_gram342_run0 0 0 3 6 (-14329785043531) false = box12112_28_gram342_left := by decide +kernel

private def box12112_28_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram342_run0 0 0 3 6 (-14329785043531) true).map Grid.toRows)
private def box12112_28_gram342_right : Option (Grid 12) := box12112_28_gram342_rightRows.map Grid.ofRows
private theorem box12112_28_gram342_right_eq : splitChild? row12112Orientation.signs box12112_28_gram342_run0 0 0 3 6 (-14329785043531) true = box12112_28_gram342_right := by decide +kernel

private def box12112_28_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram342_left.bind (run row12112Orientation.signs 4 0x8032829692868632))).map Grid.toRows)
private def box12112_28_gram343_run0 : Option (Grid 12) := box12112_28_gram343_run0Rows.map Grid.ofRows
private theorem box12112_28_gram343_run0_eq : (box12112_28_gram342_left.bind (run row12112Orientation.signs 4 0x8032829692868632)) = box12112_28_gram343_run0 := by decide +kernel

private theorem box12112_28_gram343_run : box12112_28_gram342_left.bind (run row12112Orientation.signs 4 0x8032829692868632) = box12112_28_gram343_run0 :=
  box12112_28_gram343_run0_eq

def box12112_28_gram343 : Tree 12 := .close 4 0x8032829692868632
private theorem box12112_28_gram343_checked : box12112_28_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram342_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram343_run (by decide +kernel)

private def box12112_28_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram342_right.bind (run row12112Orientation.signs 21 0x819691838163936286328132869082969062863292719071903182969286918386737063936261326032))).map Grid.toRows)
private def box12112_28_gram344_run0 : Option (Grid 12) := box12112_28_gram344_run0Rows.map Grid.ofRows
private theorem box12112_28_gram344_run0_eq : (box12112_28_gram342_right.bind (run row12112Orientation.signs 21 0x819691838163936286328132869082969062863292719071903182969286918386737063936261326032)) = box12112_28_gram344_run0 := by decide +kernel

private theorem box12112_28_gram344_run : box12112_28_gram342_right.bind (run row12112Orientation.signs 21 0x819691838163936286328132869082969062863292719071903182969286918386737063936261326032) = box12112_28_gram344_run0 :=
  box12112_28_gram344_run0_eq

def box12112_28_gram344 : Tree 12 := .close 21 0x819691838163936286328132869082969062863292719071903182969286918386737063936261326032
private theorem box12112_28_gram344_checked : box12112_28_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram342_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram344_run (by decide +kernel)

def box12112_28_gram342 : Tree 12 := .split 14 0x92717285752176327283918371839362815286328132513292712130 3 6 (-14329785043531) box12112_28_gram343 box12112_28_gram344
private theorem box12112_28_gram342_checked : box12112_28_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram330_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram342_run box12112_28_gram342_left_eq box12112_28_gram342_right_eq box12112_28_gram343_checked box12112_28_gram344_checked

def box12112_28_gram330 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram331 box12112_28_gram342
private theorem box12112_28_gram330_checked : box12112_28_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram328_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram330_run box12112_28_gram330_left_eq box12112_28_gram330_right_eq box12112_28_gram331_checked box12112_28_gram342_checked

def box12112_28_gram328 : Tree 12 := .split 9 0x936251329271867372635163516265326132 2 8 (-141507325715166) box12112_28_gram329 box12112_28_gram330
private theorem box12112_28_gram328_checked : box12112_28_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram327_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram328_run box12112_28_gram328_left_eq box12112_28_gram328_right_eq box12112_28_gram329_checked box12112_28_gram330_checked

private def box12112_28_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram327_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032))).map Grid.toRows)
private def box12112_28_gram345_run0 : Option (Grid 12) := box12112_28_gram345_run0Rows.map Grid.ofRows
private theorem box12112_28_gram345_run0_eq : (box12112_28_gram327_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032)) = box12112_28_gram345_run0 := by decide +kernel

private theorem box12112_28_gram345_run : box12112_28_gram327_right.bind (run row12112Orientation.signs 7 0x8673516350635162653261326032) = box12112_28_gram345_run0 :=
  box12112_28_gram345_run0_eq

private def box12112_28_gram345_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram345_run0 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram345_left : Option (Grid 12) := box12112_28_gram345_leftRows.map Grid.ofRows
private theorem box12112_28_gram345_left_eq : splitChild? row12112Orientation.signs box12112_28_gram345_run0 0 0 2 8 (-141507325715166) false = box12112_28_gram345_left := by decide +kernel

private def box12112_28_gram345_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram345_run0 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram345_right : Option (Grid 12) := box12112_28_gram345_rightRows.map Grid.ofRows
private theorem box12112_28_gram345_right_eq : splitChild? row12112Orientation.signs box12112_28_gram345_run0 0 0 2 8 (-141507325715166) true = box12112_28_gram345_right := by decide +kernel

private def box12112_28_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram345_left.bind (run row12112Orientation.signs 5 0x72857521928672838632))).map Grid.toRows)
private def box12112_28_gram346_run0 : Option (Grid 12) := box12112_28_gram346_run0Rows.map Grid.ofRows
private theorem box12112_28_gram346_run0_eq : (box12112_28_gram345_left.bind (run row12112Orientation.signs 5 0x72857521928672838632)) = box12112_28_gram346_run0 := by decide +kernel

private theorem box12112_28_gram346_run : box12112_28_gram345_left.bind (run row12112Orientation.signs 5 0x72857521928672838632) = box12112_28_gram346_run0 :=
  box12112_28_gram346_run0_eq

private def box12112_28_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram346_run0 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram346_left : Option (Grid 12) := box12112_28_gram346_leftRows.map Grid.ofRows
private theorem box12112_28_gram346_left_eq : splitChild? row12112Orientation.signs box12112_28_gram346_run0 0 0 2 3 (65499201282187) false = box12112_28_gram346_left := by decide +kernel

private def box12112_28_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram346_run0 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram346_right : Option (Grid 12) := box12112_28_gram346_rightRows.map Grid.ofRows
private theorem box12112_28_gram346_right_eq : splitChild? row12112Orientation.signs box12112_28_gram346_run0 0 0 2 3 (65499201282187) true = box12112_28_gram346_right := by decide +kernel

private def box12112_28_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram346_left.bind (run row12112Orientation.signs 25 0x6198819691839382936292718690907190317285918371839362815280527532813261325132703260325032927175212130))).map Grid.toRows)
private def box12112_28_gram347_run0 : Option (Grid 12) := box12112_28_gram347_run0Rows.map Grid.ofRows
private theorem box12112_28_gram347_run0_eq : (box12112_28_gram346_left.bind (run row12112Orientation.signs 25 0x6198819691839382936292718690907190317285918371839362815280527532813261325132703260325032927175212130)) = box12112_28_gram347_run0 := by decide +kernel

private theorem box12112_28_gram347_run : box12112_28_gram346_left.bind (run row12112Orientation.signs 25 0x6198819691839382936292718690907190317285918371839362815280527532813261325132703260325032927175212130) = box12112_28_gram347_run0 :=
  box12112_28_gram347_run0_eq

def box12112_28_gram347 : Tree 12 := .close 25 0x6198819691839382936292718690907190317285918371839362815280527532813261325132703260325032927175212130
private theorem box12112_28_gram347_checked : box12112_28_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram346_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram347_run (by decide +kernel)

private def box12112_28_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram346_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram348_run0 : Option (Grid 12) := box12112_28_gram348_run0Rows.map Grid.ofRows
private theorem box12112_28_gram348_run0_eq : (box12112_28_gram346_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram348_run0 := by decide +kernel

private theorem box12112_28_gram348_run : box12112_28_gram346_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram348_run0 :=
  box12112_28_gram348_run0_eq

def box12112_28_gram348 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram348_checked : box12112_28_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram346_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram348_run (by decide +kernel)

def box12112_28_gram346 : Tree 12 := .split 5 0x72857521928672838632 2 3 (65499201282187) box12112_28_gram347 box12112_28_gram348
private theorem box12112_28_gram346_checked : box12112_28_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram345_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram346_run box12112_28_gram346_left_eq box12112_28_gram346_right_eq box12112_28_gram347_checked box12112_28_gram348_checked

private theorem box12112_28_gram349_run : box12112_28_gram345_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram345_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram345_right

private def box12112_28_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram345_right 0 0 2 3 (65499201282187) false).map Grid.toRows)
private def box12112_28_gram349_left : Option (Grid 12) := box12112_28_gram349_leftRows.map Grid.ofRows
private theorem box12112_28_gram349_left_eq : splitChild? row12112Orientation.signs box12112_28_gram345_right 0 0 2 3 (65499201282187) false = box12112_28_gram349_left := by decide +kernel

private def box12112_28_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram345_right 0 0 2 3 (65499201282187) true).map Grid.toRows)
private def box12112_28_gram349_right : Option (Grid 12) := box12112_28_gram349_rightRows.map Grid.ofRows
private theorem box12112_28_gram349_right_eq : splitChild? row12112Orientation.signs box12112_28_gram345_right 0 0 2 3 (65499201282187) true = box12112_28_gram349_right := by decide +kernel

private def box12112_28_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram349_left.bind (run row12112Orientation.signs 9 0x75217285927175217285b165728351322130))).map Grid.toRows)
private def box12112_28_gram350_run0 : Option (Grid 12) := box12112_28_gram350_run0Rows.map Grid.ofRows
private theorem box12112_28_gram350_run0_eq : (box12112_28_gram349_left.bind (run row12112Orientation.signs 9 0x75217285927175217285b165728351322130)) = box12112_28_gram350_run0 := by decide +kernel

private theorem box12112_28_gram350_run : box12112_28_gram349_left.bind (run row12112Orientation.signs 9 0x75217285927175217285b165728351322130) = box12112_28_gram350_run0 :=
  box12112_28_gram350_run0_eq

private def box12112_28_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram350_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram350_left : Option (Grid 12) := box12112_28_gram350_leftRows.map Grid.ofRows
private theorem box12112_28_gram350_left_eq : splitChild? row12112Orientation.signs box12112_28_gram350_run0 0 0 3 6 (9193845359897) false = box12112_28_gram350_left := by decide +kernel

private def box12112_28_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram350_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram350_right : Option (Grid 12) := box12112_28_gram350_rightRows.map Grid.ofRows
private theorem box12112_28_gram350_right_eq : splitChild? row12112Orientation.signs box12112_28_gram350_run0 0 0 3 6 (9193845359897) true = box12112_28_gram350_right := by decide +kernel

private theorem box12112_28_gram351_run : box12112_28_gram350_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram350_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram350_left

private def box12112_28_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram350_left 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram351_left : Option (Grid 12) := box12112_28_gram351_leftRows.map Grid.ofRows
private theorem box12112_28_gram351_left_eq : splitChild? row12112Orientation.signs box12112_28_gram350_left 0 0 2 8 (-130234429369521) false = box12112_28_gram351_left := by decide +kernel

private def box12112_28_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram350_left 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram351_right : Option (Grid 12) := box12112_28_gram351_rightRows.map Grid.ofRows
private theorem box12112_28_gram351_right_eq : splitChild? row12112Orientation.signs box12112_28_gram350_left 0 0 2 8 (-130234429369521) true = box12112_28_gram351_right := by decide +kernel

private def box12112_28_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram351_left.bind (run row12112Orientation.signs 3 0x728575217283))).map Grid.toRows)
private def box12112_28_gram352_run0 : Option (Grid 12) := box12112_28_gram352_run0Rows.map Grid.ofRows
private theorem box12112_28_gram352_run0_eq : (box12112_28_gram351_left.bind (run row12112Orientation.signs 3 0x728575217283)) = box12112_28_gram352_run0 := by decide +kernel

private theorem box12112_28_gram352_run : box12112_28_gram351_left.bind (run row12112Orientation.signs 3 0x728575217283) = box12112_28_gram352_run0 :=
  box12112_28_gram352_run0_eq

private def box12112_28_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram352_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram352_left : Option (Grid 12) := box12112_28_gram352_leftRows.map Grid.ofRows
private theorem box12112_28_gram352_left_eq : splitChild? row12112Orientation.signs box12112_28_gram352_run0 0 0 2 3 (59379061444941) false = box12112_28_gram352_left := by decide +kernel

private def box12112_28_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram352_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram352_right : Option (Grid 12) := box12112_28_gram352_rightRows.map Grid.ofRows
private theorem box12112_28_gram352_right_eq : splitChild? row12112Orientation.signs box12112_28_gram352_run0 0 0 2 3 (59379061444941) true = box12112_28_gram352_right := by decide +kernel

private def box12112_28_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram352_left.bind (run row12112Orientation.signs 32 0x61946481869064809086816384919071403186909183706393629062439192719071928676837283918370639362906286528152805286327632653281327132613251326032503292712130))).map Grid.toRows)
private def box12112_28_gram353_run0 : Option (Grid 12) := box12112_28_gram353_run0Rows.map Grid.ofRows
private theorem box12112_28_gram353_run0_eq : (box12112_28_gram352_left.bind (run row12112Orientation.signs 32 0x61946481869064809086816384919071403186909183706393629062439192719071928676837283918370639362906286528152805286327632653281327132613251326032503292712130)) = box12112_28_gram353_run0 := by decide +kernel

private def box12112_28_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram353_run0.bind (run row12112Orientation.signs 6 0x619464818690648090868163))).map Grid.toRows)
private def box12112_28_gram353_run32 : Option (Grid 12) := box12112_28_gram353_run32Rows.map Grid.ofRows
private theorem box12112_28_gram353_run32_eq : (box12112_28_gram353_run0.bind (run row12112Orientation.signs 6 0x619464818690648090868163)) = box12112_28_gram353_run32 := by decide +kernel

private theorem box12112_28_gram353_run : box12112_28_gram352_left.bind (run row12112Orientation.signs 38 0x61946481869064809086816384919071403186909183706393629062439192719071928676837283918370639362906286528152805286327632653281327132613251326032503292712130) = box12112_28_gram353_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x61946481869064809086816384919071403186909183706393629062439192719071928676837283918370639362906286528152805286327632653281327132613251326032503292712130 box12112_28_gram353_run0_eq (box12112_28_gram353_run32_eq)

def box12112_28_gram353 : Tree 12 := .close 38 0x61946481869064809086816384919071403186909183706393629062439192719071928676837283918370639362906286528152805286327632653281327132613251326032503292712130
private theorem box12112_28_gram353_checked : box12112_28_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram352_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram353_run (by decide +kernel)

private def box12112_28_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram352_right.bind (run row12112Orientation.signs 15 0x819681638692927192867283918386739362863281327132613292712130))).map Grid.toRows)
private def box12112_28_gram354_run0 : Option (Grid 12) := box12112_28_gram354_run0Rows.map Grid.ofRows
private theorem box12112_28_gram354_run0_eq : (box12112_28_gram352_right.bind (run row12112Orientation.signs 15 0x819681638692927192867283918386739362863281327132613292712130)) = box12112_28_gram354_run0 := by decide +kernel

private theorem box12112_28_gram354_run : box12112_28_gram352_right.bind (run row12112Orientation.signs 15 0x819681638692927192867283918386739362863281327132613292712130) = box12112_28_gram354_run0 :=
  box12112_28_gram354_run0_eq

def box12112_28_gram354 : Tree 12 := .close 15 0x819681638692927192867283918386739362863281327132613292712130
private theorem box12112_28_gram354_checked : box12112_28_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram352_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram354_run (by decide +kernel)

def box12112_28_gram352 : Tree 12 := .split 3 0x728575217283 2 3 (59379061444941) box12112_28_gram353 box12112_28_gram354
private theorem box12112_28_gram352_checked : box12112_28_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram352_run box12112_28_gram352_left_eq box12112_28_gram352_right_eq box12112_28_gram353_checked box12112_28_gram354_checked

private def box12112_28_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram351_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b3728173b2637132728372855382))).map Grid.toRows)
private def box12112_28_gram355_run0 : Option (Grid 12) := box12112_28_gram355_run0Rows.map Grid.ofRows
private theorem box12112_28_gram355_run0_eq : (box12112_28_gram351_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b3728173b2637132728372855382)) = box12112_28_gram355_run0 := by decide +kernel

private theorem box12112_28_gram355_run : box12112_28_gram351_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b3728173b2637132728372855382) = box12112_28_gram355_run0 :=
  box12112_28_gram355_run0_eq

private def box12112_28_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram355_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram355_left : Option (Grid 12) := box12112_28_gram355_leftRows.map Grid.ofRows
private theorem box12112_28_gram355_left_eq : splitChild? row12112Orientation.signs box12112_28_gram355_run0 0 0 2 3 (59379061444941) false = box12112_28_gram355_left := by decide +kernel

private def box12112_28_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram355_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram355_right : Option (Grid 12) := box12112_28_gram355_rightRows.map Grid.ofRows
private theorem box12112_28_gram355_right_eq : splitChild? row12112Orientation.signs box12112_28_gram355_run0 0 0 2 3 (59379061444941) true = box12112_28_gram355_right := by decide +kernel

private def box12112_28_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram355_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b263518293626532813292712130))).map Grid.toRows)
private def box12112_28_gram356_run0 : Option (Grid 12) := box12112_28_gram356_run0Rows.map Grid.ofRows
private theorem box12112_28_gram356_run0_eq : (box12112_28_gram355_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b263518293626532813292712130)) = box12112_28_gram356_run0 := by decide +kernel

private theorem box12112_28_gram356_run : box12112_28_gram355_left.bind (run row12112Orientation.signs 13 0x21b7b1a5a19472839183b563b263518293626532813292712130) = box12112_28_gram356_run0 :=
  box12112_28_gram356_run0_eq

def box12112_28_gram356 : Tree 12 := .close 13 0x21b7b1a5a19472839183b563b263518293626532813292712130
private theorem box12112_28_gram356_checked : box12112_28_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram355_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram356_run (by decide +kernel)

private def box12112_28_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram355_right.bind (run row12112Orientation.signs 28 0x543254b142b1b57154614251752151ba61b7b1a5a194768372839183b563538251829362863276326532b132813271326132513292712130))).map Grid.toRows)
private def box12112_28_gram357_run0 : Option (Grid 12) := box12112_28_gram357_run0Rows.map Grid.ofRows
private theorem box12112_28_gram357_run0_eq : (box12112_28_gram355_right.bind (run row12112Orientation.signs 28 0x543254b142b1b57154614251752151ba61b7b1a5a194768372839183b563538251829362863276326532b132813271326132513292712130)) = box12112_28_gram357_run0 := by decide +kernel

private theorem box12112_28_gram357_run : box12112_28_gram355_right.bind (run row12112Orientation.signs 28 0x543254b142b1b57154614251752151ba61b7b1a5a194768372839183b563538251829362863276326532b132813271326132513292712130) = box12112_28_gram357_run0 :=
  box12112_28_gram357_run0_eq

def box12112_28_gram357 : Tree 12 := .close 28 0x543254b142b1b57154614251752151ba61b7b1a5a194768372839183b563538251829362863276326532b132813271326132513292712130
private theorem box12112_28_gram357_checked : box12112_28_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram355_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram357_run (by decide +kernel)

def box12112_28_gram355 : Tree 12 := .split 13 0xb372b263b372b263b372b263b3728173b2637132728372855382 2 3 (59379061444941) box12112_28_gram356 box12112_28_gram357
private theorem box12112_28_gram355_checked : box12112_28_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram355_run box12112_28_gram355_left_eq box12112_28_gram355_right_eq box12112_28_gram356_checked box12112_28_gram357_checked

def box12112_28_gram351 : Tree 12 := .split 0 0x0 2 8 (-130234429369521) box12112_28_gram352 box12112_28_gram355
private theorem box12112_28_gram351_checked : box12112_28_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram350_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram351_run box12112_28_gram351_left_eq box12112_28_gram351_right_eq box12112_28_gram352_checked box12112_28_gram355_checked

private def box12112_28_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram350_right.bind (run row12112Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box12112_28_gram358_run0 : Option (Grid 12) := box12112_28_gram358_run0Rows.map Grid.ofRows
private theorem box12112_28_gram358_run0_eq : (box12112_28_gram350_right.bind (run row12112Orientation.signs 2 0x90626032)) = box12112_28_gram358_run0 := by decide +kernel

private theorem box12112_28_gram358_run : box12112_28_gram350_right.bind (run row12112Orientation.signs 2 0x90626032) = box12112_28_gram358_run0 :=
  box12112_28_gram358_run0_eq

private def box12112_28_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram358_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram358_left : Option (Grid 12) := box12112_28_gram358_leftRows.map Grid.ofRows
private theorem box12112_28_gram358_left_eq : splitChild? row12112Orientation.signs box12112_28_gram358_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram358_left := by decide +kernel

private def box12112_28_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram358_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram358_right : Option (Grid 12) := box12112_28_gram358_rightRows.map Grid.ofRows
private theorem box12112_28_gram358_right_eq : splitChild? row12112Orientation.signs box12112_28_gram358_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram358_right := by decide +kernel

private def box12112_28_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram358_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132907172857521b3877132b8607285a1949183b063706393629271752172857683728386328132))).map Grid.toRows)
private def box12112_28_gram359_run0 : Option (Grid 12) := box12112_28_gram359_run0Rows.map Grid.ofRows
private theorem box12112_28_gram359_run0_eq : (box12112_28_gram358_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132907172857521b3877132b8607285a1949183b063706393629271752172857683728386328132)) = box12112_28_gram359_run0 := by decide +kernel

private def box12112_28_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram359_run0.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_28_gram359_run32 : Option (Grid 12) := box12112_28_gram359_run32Rows.map Grid.ofRows
private theorem box12112_28_gram359_run32_eq : (box12112_28_gram359_run0.bind (run row12112Orientation.signs 1 0xb263)) = box12112_28_gram359_run32 := by decide +kernel

private theorem box12112_28_gram359_run : box12112_28_gram358_left.bind (run row12112Orientation.signs 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132907172857521b3877132b8607285a1949183b063706393629271752172857683728386328132) = box12112_28_gram359_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132907172857521b3877132b8607285a1949183b063706393629271752172857683728386328132 box12112_28_gram359_run0_eq (box12112_28_gram359_run32_eq)

private def box12112_28_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram359_run32 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram359_left : Option (Grid 12) := box12112_28_gram359_leftRows.map Grid.ofRows
private theorem box12112_28_gram359_left_eq : splitChild? row12112Orientation.signs box12112_28_gram359_run32 0 0 2 3 (59379061444941) false = box12112_28_gram359_left := by decide +kernel

private def box12112_28_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram359_run32 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram359_right : Option (Grid 12) := box12112_28_gram359_rightRows.map Grid.ofRows
private theorem box12112_28_gram359_right_eq : splitChild? row12112Orientation.signs box12112_28_gram359_run32 0 0 2 3 (59379061444941) true = box12112_28_gram359_right := by decide +kernel

private def box12112_28_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram359_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a152b432b132a2b1b3214321b1a5b563b2634253b372b13243915461b3214210b1a572839183b563b263b372b1729362653281326132513292712130))).map Grid.toRows)
private def box12112_28_gram360_run0 : Option (Grid 12) := box12112_28_gram360_run0Rows.map Grid.ofRows
private theorem box12112_28_gram360_run0_eq : (box12112_28_gram359_left.bind (run row12112Orientation.signs 32 0x51bab1a4a194b563a152b432b132a2b1b3214321b1a5b563b2634253b372b13243915461b3214210b1a572839183b563b263b372b1729362653281326132513292712130)) = box12112_28_gram360_run0 := by decide +kernel

private def box12112_28_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram360_run0.bind (run row12112Orientation.signs 2 0x51bab1a4))).map Grid.toRows)
private def box12112_28_gram360_run32 : Option (Grid 12) := box12112_28_gram360_run32Rows.map Grid.ofRows
private theorem box12112_28_gram360_run32_eq : (box12112_28_gram360_run0.bind (run row12112Orientation.signs 2 0x51bab1a4)) = box12112_28_gram360_run32 := by decide +kernel

private theorem box12112_28_gram360_run : box12112_28_gram359_left.bind (run row12112Orientation.signs 34 0x51bab1a4a194b563a152b432b132a2b1b3214321b1a5b563b2634253b372b13243915461b3214210b1a572839183b563b263b372b1729362653281326132513292712130) = box12112_28_gram360_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51bab1a4a194b563a152b432b132a2b1b3214321b1a5b563b2634253b372b13243915461b3214210b1a572839183b563b263b372b1729362653281326132513292712130 box12112_28_gram360_run0_eq (box12112_28_gram360_run32_eq)

def box12112_28_gram360 : Tree 12 := .close 34 0x51bab1a4a194b563a152b432b132a2b1b3214321b1a5b563b2634253b372b13243915461b3214210b1a572839183b563b263b372b1729362653281326132513292712130
private theorem box12112_28_gram360_checked : box12112_28_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram360_run (by decide +kernel)

private def box12112_28_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram359_right.bind (run row12112Orientation.signs 32 0x8462869142818461864186906480619881969086429391839362906284914391907186909286918386737063936290628152805286327632813261326032503292712130))).map Grid.toRows)
private def box12112_28_gram361_run0 : Option (Grid 12) := box12112_28_gram361_run0Rows.map Grid.ofRows
private theorem box12112_28_gram361_run0_eq : (box12112_28_gram359_right.bind (run row12112Orientation.signs 32 0x8462869142818461864186906480619881969086429391839362906284914391907186909286918386737063936290628152805286327632813261326032503292712130)) = box12112_28_gram361_run0 := by decide +kernel

private def box12112_28_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram361_run0.bind (run row12112Orientation.signs 2 0x84628691))).map Grid.toRows)
private def box12112_28_gram361_run32 : Option (Grid 12) := box12112_28_gram361_run32Rows.map Grid.ofRows
private theorem box12112_28_gram361_run32_eq : (box12112_28_gram361_run0.bind (run row12112Orientation.signs 2 0x84628691)) = box12112_28_gram361_run32 := by decide +kernel

private theorem box12112_28_gram361_run : box12112_28_gram359_right.bind (run row12112Orientation.signs 34 0x8462869142818461864186906480619881969086429391839362906284914391907186909286918386737063936290628152805286327632813261326032503292712130) = box12112_28_gram361_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8462869142818461864186906480619881969086429391839362906284914391907186909286918386737063936290628152805286327632813261326032503292712130 box12112_28_gram361_run0_eq (box12112_28_gram361_run32_eq)

def box12112_28_gram361 : Tree 12 := .close 34 0x8462869142818461864186906480619881969086429391839362906284914391907186909286918386737063936290628152805286327632813261326032503292712130
private theorem box12112_28_gram361_checked : box12112_28_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram361_run (by decide +kernel)

def box12112_28_gram359 : Tree 12 := .split 33 0xb263b372b263b372b263b372b263b372b263b372b263b372b2637132907172857521b3877132b8607285a1949183b063706393629271752172857683728386328132 2 3 (59379061444941) box12112_28_gram360 box12112_28_gram361
private theorem box12112_28_gram359_checked : box12112_28_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram358_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram359_run box12112_28_gram359_left_eq box12112_28_gram359_right_eq box12112_28_gram360_checked box12112_28_gram361_checked

private def box12112_28_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram358_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b372b26381737132728372855382))).map Grid.toRows)
private def box12112_28_gram362_run0 : Option (Grid 12) := box12112_28_gram362_run0Rows.map Grid.ofRows
private theorem box12112_28_gram362_run0_eq : (box12112_28_gram358_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b372b26381737132728372855382)) = box12112_28_gram362_run0 := by decide +kernel

private theorem box12112_28_gram362_run : box12112_28_gram358_right.bind (run row12112Orientation.signs 13 0xb372b263b372b263b372b263b372b26381737132728372855382) = box12112_28_gram362_run0 :=
  box12112_28_gram362_run0_eq

private def box12112_28_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram362_run0 0 0 2 3 (59379061444941) false).map Grid.toRows)
private def box12112_28_gram362_left : Option (Grid 12) := box12112_28_gram362_leftRows.map Grid.ofRows
private theorem box12112_28_gram362_left_eq : splitChild? row12112Orientation.signs box12112_28_gram362_run0 0 0 2 3 (59379061444941) false = box12112_28_gram362_left := by decide +kernel

private def box12112_28_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram362_run0 0 0 2 3 (59379061444941) true).map Grid.toRows)
private def box12112_28_gram362_right : Option (Grid 12) := box12112_28_gram362_rightRows.map Grid.ofRows
private theorem box12112_28_gram362_right_eq : splitChild? row12112Orientation.signs box12112_28_gram362_run0 0 0 2 3 (59379061444941) true = box12112_28_gram362_right := by decide +kernel

private def box12112_28_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram362_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130))).map Grid.toRows)
private def box12112_28_gram363_run0 : Option (Grid 12) := box12112_28_gram363_run0Rows.map Grid.ofRows
private theorem box12112_28_gram363_run0_eq : (box12112_28_gram362_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130)) = box12112_28_gram363_run0 := by decide +kernel

private theorem box12112_28_gram363_run : box12112_28_gram362_left.bind (run row12112Orientation.signs 11 0xb1a5a1949183b563518293626532b132813292712130) = box12112_28_gram363_run0 :=
  box12112_28_gram363_run0_eq

def box12112_28_gram363 : Tree 12 := .close 11 0xb1a5a1949183b563518293626532b132813292712130
private theorem box12112_28_gram363_checked : box12112_28_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram363_run (by decide +kernel)

private def box12112_28_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram362_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram364_run0 : Option (Grid 12) := box12112_28_gram364_run0Rows.map Grid.ofRows
private theorem box12112_28_gram364_run0_eq : (box12112_28_gram362_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130)) = box12112_28_gram364_run0 := by decide +kernel

private theorem box12112_28_gram364_run : box12112_28_gram362_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130) = box12112_28_gram364_run0 :=
  box12112_28_gram364_run0_eq

def box12112_28_gram364 : Tree 12 := .close 13 0xb1a5a1949183b5635382518293626532b1328132513292712130
private theorem box12112_28_gram364_checked : box12112_28_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram362_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram364_run (by decide +kernel)

def box12112_28_gram362 : Tree 12 := .split 13 0xb372b263b372b263b372b263b372b26381737132728372855382 2 3 (59379061444941) box12112_28_gram363 box12112_28_gram364
private theorem box12112_28_gram362_checked : box12112_28_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram358_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram362_run box12112_28_gram362_left_eq box12112_28_gram362_right_eq box12112_28_gram363_checked box12112_28_gram364_checked

def box12112_28_gram358 : Tree 12 := .split 2 0x90626032 2 8 (-130234429369521) box12112_28_gram359 box12112_28_gram362
private theorem box12112_28_gram358_checked : box12112_28_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram350_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram358_run box12112_28_gram358_left_eq box12112_28_gram358_right_eq box12112_28_gram359_checked box12112_28_gram362_checked

def box12112_28_gram350 : Tree 12 := .split 9 0x75217285927175217285b165728351322130 3 6 (9193845359897) box12112_28_gram351 box12112_28_gram358
private theorem box12112_28_gram350_checked : box12112_28_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram349_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram350_run box12112_28_gram350_left_eq box12112_28_gram350_right_eq box12112_28_gram351_checked box12112_28_gram358_checked

private def box12112_28_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram349_right.bind (run row12112Orientation.signs 9 0x927175217285752172834253813251322130))).map Grid.toRows)
private def box12112_28_gram365_run0 : Option (Grid 12) := box12112_28_gram365_run0Rows.map Grid.ofRows
private theorem box12112_28_gram365_run0_eq : (box12112_28_gram349_right.bind (run row12112Orientation.signs 9 0x927175217285752172834253813251322130)) = box12112_28_gram365_run0 := by decide +kernel

private theorem box12112_28_gram365_run : box12112_28_gram349_right.bind (run row12112Orientation.signs 9 0x927175217285752172834253813251322130) = box12112_28_gram365_run0 :=
  box12112_28_gram365_run0_eq

private def box12112_28_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram365_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram365_left : Option (Grid 12) := box12112_28_gram365_leftRows.map Grid.ofRows
private theorem box12112_28_gram365_left_eq : splitChild? row12112Orientation.signs box12112_28_gram365_run0 0 0 3 6 (9193845359897) false = box12112_28_gram365_left := by decide +kernel

private def box12112_28_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram365_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram365_right : Option (Grid 12) := box12112_28_gram365_rightRows.map Grid.ofRows
private theorem box12112_28_gram365_right_eq : splitChild? row12112Orientation.signs box12112_28_gram365_run0 0 0 3 6 (9193845359897) true = box12112_28_gram365_right := by decide +kernel

private def box12112_28_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram365_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032))).map Grid.toRows)
private def box12112_28_gram366_run0 : Option (Grid 12) := box12112_28_gram366_run0Rows.map Grid.ofRows
private theorem box12112_28_gram366_run0_eq : (box12112_28_gram365_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032)) = box12112_28_gram366_run0 := by decide +kernel

private theorem box12112_28_gram366_run : box12112_28_gram365_left.bind (run row12112Orientation.signs 7 0x7063927176839183936286326032) = box12112_28_gram366_run0 :=
  box12112_28_gram366_run0_eq

private def box12112_28_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram366_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram366_left : Option (Grid 12) := box12112_28_gram366_leftRows.map Grid.ofRows
private theorem box12112_28_gram366_left_eq : splitChild? row12112Orientation.signs box12112_28_gram366_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram366_left := by decide +kernel

private def box12112_28_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram366_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram366_right : Option (Grid 12) := box12112_28_gram366_rightRows.map Grid.ofRows
private theorem box12112_28_gram366_right_eq : splitChild? row12112Orientation.signs box12112_28_gram366_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram366_right := by decide +kernel

private def box12112_28_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram366_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_28_gram367_run0 : Option (Grid 12) := box12112_28_gram367_run0Rows.map Grid.ofRows
private theorem box12112_28_gram367_run0_eq : (box12112_28_gram366_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_28_gram367_run0 := by decide +kernel

private theorem box12112_28_gram367_run : box12112_28_gram366_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_28_gram367_run0 :=
  box12112_28_gram367_run0_eq

def box12112_28_gram367 : Tree 12 := .close 2 0x82968632
private theorem box12112_28_gram367_checked : box12112_28_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram367_run (by decide +kernel)

private def box12112_28_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram366_right.bind (run row12112Orientation.signs 5 0x90719031728571838152))).map Grid.toRows)
private def box12112_28_gram368_run0 : Option (Grid 12) := box12112_28_gram368_run0Rows.map Grid.ofRows
private theorem box12112_28_gram368_run0_eq : (box12112_28_gram366_right.bind (run row12112Orientation.signs 5 0x90719031728571838152)) = box12112_28_gram368_run0 := by decide +kernel

private theorem box12112_28_gram368_run : box12112_28_gram366_right.bind (run row12112Orientation.signs 5 0x90719031728571838152) = box12112_28_gram368_run0 :=
  box12112_28_gram368_run0_eq

private def box12112_28_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram368_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram368_left : Option (Grid 12) := box12112_28_gram368_leftRows.map Grid.ofRows
private theorem box12112_28_gram368_left_eq : splitChild? row12112Orientation.signs box12112_28_gram368_run0 0 0 2 3 (71619341119433) false = box12112_28_gram368_left := by decide +kernel

private def box12112_28_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram368_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram368_right : Option (Grid 12) := box12112_28_gram368_rightRows.map Grid.ofRows
private theorem box12112_28_gram368_right_eq : splitChild? row12112Orientation.signs box12112_28_gram368_run0 0 0 2 3 (71619341119433) true = box12112_28_gram368_right := by decide +kernel

private def box12112_28_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram368_left.bind (run row12112Orientation.signs 26 0x61988196816386929271928691837183816393829362927186909286728390628652805286326532813271326132603250322130))).map Grid.toRows)
private def box12112_28_gram369_run0 : Option (Grid 12) := box12112_28_gram369_run0Rows.map Grid.ofRows
private theorem box12112_28_gram369_run0_eq : (box12112_28_gram368_left.bind (run row12112Orientation.signs 26 0x61988196816386929271928691837183816393829362927186909286728390628652805286326532813271326132603250322130)) = box12112_28_gram369_run0 := by decide +kernel

private theorem box12112_28_gram369_run : box12112_28_gram368_left.bind (run row12112Orientation.signs 26 0x61988196816386929271928691837183816393829362927186909286728390628652805286326532813271326132603250322130) = box12112_28_gram369_run0 :=
  box12112_28_gram369_run0_eq

def box12112_28_gram369 : Tree 12 := .close 26 0x61988196816386929271928691837183816393829362927186909286728390628652805286326532813271326132603250322130
private theorem box12112_28_gram369_checked : box12112_28_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram369_run (by decide +kernel)

private def box12112_28_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram368_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_28_gram370_run0 : Option (Grid 12) := box12112_28_gram370_run0Rows.map Grid.ofRows
private theorem box12112_28_gram370_run0_eq : (box12112_28_gram368_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_28_gram370_run0 := by decide +kernel

private theorem box12112_28_gram370_run : box12112_28_gram368_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_28_gram370_run0 :=
  box12112_28_gram370_run0_eq

def box12112_28_gram370 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_28_gram370_checked : box12112_28_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram368_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram370_run (by decide +kernel)

def box12112_28_gram368 : Tree 12 := .split 5 0x90719031728571838152 2 3 (71619341119433) box12112_28_gram369 box12112_28_gram370
private theorem box12112_28_gram368_checked : box12112_28_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram366_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram368_run box12112_28_gram368_left_eq box12112_28_gram368_right_eq box12112_28_gram369_checked box12112_28_gram370_checked

def box12112_28_gram366 : Tree 12 := .split 7 0x7063927176839183936286326032 2 8 (-130234429369521) box12112_28_gram367 box12112_28_gram368
private theorem box12112_28_gram366_checked : box12112_28_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram365_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram366_run box12112_28_gram366_left_eq box12112_28_gram366_right_eq box12112_28_gram367_checked box12112_28_gram368_checked

private def box12112_28_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram365_right.bind (run row12112Orientation.signs 5 0x86739362906261326032))).map Grid.toRows)
private def box12112_28_gram371_run0 : Option (Grid 12) := box12112_28_gram371_run0Rows.map Grid.ofRows
private theorem box12112_28_gram371_run0_eq : (box12112_28_gram365_right.bind (run row12112Orientation.signs 5 0x86739362906261326032)) = box12112_28_gram371_run0 := by decide +kernel

private theorem box12112_28_gram371_run : box12112_28_gram365_right.bind (run row12112Orientation.signs 5 0x86739362906261326032) = box12112_28_gram371_run0 :=
  box12112_28_gram371_run0_eq

private def box12112_28_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram371_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram371_left : Option (Grid 12) := box12112_28_gram371_leftRows.map Grid.ofRows
private theorem box12112_28_gram371_left_eq : splitChild? row12112Orientation.signs box12112_28_gram371_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram371_left := by decide +kernel

private def box12112_28_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram371_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram371_right : Option (Grid 12) := box12112_28_gram371_rightRows.map Grid.ofRows
private theorem box12112_28_gram371_right_eq : splitChild? row12112Orientation.signs box12112_28_gram371_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram371_right := by decide +kernel

private def box12112_28_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram371_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132))).map Grid.toRows)
private def box12112_28_gram372_run0 : Option (Grid 12) := box12112_28_gram372_run0Rows.map Grid.ofRows
private theorem box12112_28_gram372_run0_eq : (box12112_28_gram371_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132)) = box12112_28_gram372_run0 := by decide +kernel

private theorem box12112_28_gram372_run : box12112_28_gram371_left.bind (run row12112Orientation.signs 6 0x619881969183815286328132) = box12112_28_gram372_run0 :=
  box12112_28_gram372_run0_eq

def box12112_28_gram372 : Tree 12 := .close 6 0x619881969183815286328132
private theorem box12112_28_gram372_checked : box12112_28_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram371_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram372_run (by decide +kernel)

private def box12112_28_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram371_right.bind (run row12112Orientation.signs 13 0x8690907191838673706393627632927172859183718381528132))).map Grid.toRows)
private def box12112_28_gram373_run0 : Option (Grid 12) := box12112_28_gram373_run0Rows.map Grid.ofRows
private theorem box12112_28_gram373_run0_eq : (box12112_28_gram371_right.bind (run row12112Orientation.signs 13 0x8690907191838673706393627632927172859183718381528132)) = box12112_28_gram373_run0 := by decide +kernel

private theorem box12112_28_gram373_run : box12112_28_gram371_right.bind (run row12112Orientation.signs 13 0x8690907191838673706393627632927172859183718381528132) = box12112_28_gram373_run0 :=
  box12112_28_gram373_run0_eq

private def box12112_28_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram373_run0 0 0 2 3 (71619341119433) false).map Grid.toRows)
private def box12112_28_gram373_left : Option (Grid 12) := box12112_28_gram373_leftRows.map Grid.ofRows
private theorem box12112_28_gram373_left_eq : splitChild? row12112Orientation.signs box12112_28_gram373_run0 0 0 2 3 (71619341119433) false = box12112_28_gram373_left := by decide +kernel

private def box12112_28_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram373_run0 0 0 2 3 (71619341119433) true).map Grid.toRows)
private def box12112_28_gram373_right : Option (Grid 12) := box12112_28_gram373_rightRows.map Grid.ofRows
private theorem box12112_28_gram373_right_eq : splitChild? row12112Orientation.signs box12112_28_gram373_run0 0 0 2 3 (71619341119433) true = box12112_28_gram373_right := by decide +kernel

private def box12112_28_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram373_left.bind (run row12112Orientation.signs 12 0x619464304063403143214391421091839362613260322130))).map Grid.toRows)
private def box12112_28_gram374_run0 : Option (Grid 12) := box12112_28_gram374_run0Rows.map Grid.ofRows
private theorem box12112_28_gram374_run0_eq : (box12112_28_gram373_left.bind (run row12112Orientation.signs 12 0x619464304063403143214391421091839362613260322130)) = box12112_28_gram374_run0 := by decide +kernel

private theorem box12112_28_gram374_run : box12112_28_gram373_left.bind (run row12112Orientation.signs 12 0x619464304063403143214391421091839362613260322130) = box12112_28_gram374_run0 :=
  box12112_28_gram374_run0_eq

def box12112_28_gram374 : Tree 12 := .close 12 0x619464304063403143214391421091839362613260322130
private theorem box12112_28_gram374_checked : box12112_28_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram374_run (by decide +kernel)

private def box12112_28_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram373_right.bind (run row12112Orientation.signs 10 0x8196918386929362927192868632813261322130))).map Grid.toRows)
private def box12112_28_gram375_run0 : Option (Grid 12) := box12112_28_gram375_run0Rows.map Grid.ofRows
private theorem box12112_28_gram375_run0_eq : (box12112_28_gram373_right.bind (run row12112Orientation.signs 10 0x8196918386929362927192868632813261322130)) = box12112_28_gram375_run0 := by decide +kernel

private theorem box12112_28_gram375_run : box12112_28_gram373_right.bind (run row12112Orientation.signs 10 0x8196918386929362927192868632813261322130) = box12112_28_gram375_run0 :=
  box12112_28_gram375_run0_eq

def box12112_28_gram375 : Tree 12 := .close 10 0x8196918386929362927192868632813261322130
private theorem box12112_28_gram375_checked : box12112_28_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram373_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram375_run (by decide +kernel)

def box12112_28_gram373 : Tree 12 := .split 13 0x8690907191838673706393627632927172859183718381528132 2 3 (71619341119433) box12112_28_gram374 box12112_28_gram375
private theorem box12112_28_gram373_checked : box12112_28_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram371_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram373_run box12112_28_gram373_left_eq box12112_28_gram373_right_eq box12112_28_gram374_checked box12112_28_gram375_checked

def box12112_28_gram371 : Tree 12 := .split 5 0x86739362906261326032 2 8 (-130234429369521) box12112_28_gram372 box12112_28_gram373
private theorem box12112_28_gram371_checked : box12112_28_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram365_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram371_run box12112_28_gram371_left_eq box12112_28_gram371_right_eq box12112_28_gram372_checked box12112_28_gram373_checked

def box12112_28_gram365 : Tree 12 := .split 9 0x927175217285752172834253813251322130 3 6 (9193845359897) box12112_28_gram366 box12112_28_gram371
private theorem box12112_28_gram365_checked : box12112_28_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram365_run box12112_28_gram365_left_eq box12112_28_gram365_right_eq box12112_28_gram366_checked box12112_28_gram371_checked

def box12112_28_gram349 : Tree 12 := .split 0 0x0 2 3 (65499201282187) box12112_28_gram350 box12112_28_gram365
private theorem box12112_28_gram349_checked : box12112_28_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram345_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram349_run box12112_28_gram349_left_eq box12112_28_gram349_right_eq box12112_28_gram350_checked box12112_28_gram365_checked

def box12112_28_gram345 : Tree 12 := .split 7 0x8673516350635162653261326032 2 8 (-141507325715166) box12112_28_gram346 box12112_28_gram349
private theorem box12112_28_gram345_checked : box12112_28_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram327_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram345_run box12112_28_gram345_left_eq box12112_28_gram345_right_eq box12112_28_gram346_checked box12112_28_gram349_checked

def box12112_28_gram327 : Tree 12 := .split 2 0x72832130 3 6 (-2567969841817) box12112_28_gram328 box12112_28_gram345
theorem box12112_28_gram327_checked : box12112_28_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram211_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram327_run box12112_28_gram327_left_eq box12112_28_gram327_right_eq box12112_28_gram328_checked box12112_28_gram345_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
