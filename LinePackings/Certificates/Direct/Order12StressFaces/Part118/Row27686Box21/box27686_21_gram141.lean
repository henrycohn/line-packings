module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram140_left.bind (run row27686Orientation.signs 32 0x4231703150314031b721732163215321713021303210b16590735263765376326132437170317321632197407130213063203210732153217021602121303210923121303210a974917450214370974092307130213032109574217354713271974170417531))).map Grid.toRows)
private def box27686_21_gram141_run0 : Option (Grid 12) := box27686_21_gram141_run0Rows.map Grid.ofRows
private theorem box27686_21_gram141_run0_eq : (box27686_21_gram140_left.bind (run row27686Orientation.signs 32 0x4231703150314031b721732163215321713021303210b16590735263765376326132437170317321632197407130213063203210732153217021602121303210923121303210a974917450214370974092307130213032109574217354713271974170417531)) = box27686_21_gram141_run0 := by decide +kernel

private def box27686_21_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram141_run0.bind (run row27686Orientation.signs 19 0x4231703150314031b721732163215321713021303210b1659073526376537632613243717031))).map Grid.toRows)
private def box27686_21_gram141_run32 : Option (Grid 12) := box27686_21_gram141_run32Rows.map Grid.ofRows
private theorem box27686_21_gram141_run32_eq : (box27686_21_gram141_run0.bind (run row27686Orientation.signs 19 0x4231703150314031b721732163215321713021303210b1659073526376537632613243717031)) = box27686_21_gram141_run32 := by decide +kernel

private theorem box27686_21_gram141_run : box27686_21_gram140_left.bind (run row27686Orientation.signs 51 0x4231703150314031b721732163215321713021303210b16590735263765376326132437170317321632197407130213063203210732153217021602121303210923121303210a974917450214370974092307130213032109574217354713271974170417531) = box27686_21_gram141_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x4231703150314031b721732163215321713021303210b16590735263765376326132437170317321632197407130213063203210732153217021602121303210923121303210a974917450214370974092307130213032109574217354713271974170417531 box27686_21_gram141_run0_eq (box27686_21_gram141_run32_eq)

private def box27686_21_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram141_run32 0 0 1 10 (158827235205776) false).map Grid.toRows)
private def box27686_21_gram141_left : Option (Grid 12) := box27686_21_gram141_leftRows.map Grid.ofRows
private theorem box27686_21_gram141_left_eq : splitChild? row27686Orientation.signs box27686_21_gram141_run32 0 0 1 10 (158827235205776) false = box27686_21_gram141_left := by decide +kernel

private def box27686_21_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram141_run32 0 0 1 10 (158827235205776) true).map Grid.toRows)
private def box27686_21_gram141_right : Option (Grid 12) := box27686_21_gram141_rightRows.map Grid.ofRows
private theorem box27686_21_gram141_right_eq : splitChild? row27686Orientation.signs box27686_21_gram141_run32 0 0 1 10 (158827235205776) true = box27686_21_gram141_right := by decide +kernel

private def box27686_21_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram141_left.bind (run row27686Orientation.signs 16 0xb1948793b4929870b29687a380a3967392739173a4714271a051a34197407130))).map Grid.toRows)
private def box27686_21_gram142_run0 : Option (Grid 12) := box27686_21_gram142_run0Rows.map Grid.ofRows
private theorem box27686_21_gram142_run0_eq : (box27686_21_gram141_left.bind (run row27686Orientation.signs 16 0xb1948793b4929870b29687a380a3967392739173a4714271a051a34197407130)) = box27686_21_gram142_run0 := by decide +kernel

private theorem box27686_21_gram142_run : box27686_21_gram141_left.bind (run row27686Orientation.signs 16 0xb1948793b4929870b29687a380a3967392739173a4714271a051a34197407130) = box27686_21_gram142_run0 :=
  box27686_21_gram142_run0_eq

private def box27686_21_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram142_run0 0 0 1 10 (137614187679671) false).map Grid.toRows)
private def box27686_21_gram142_left : Option (Grid 12) := box27686_21_gram142_leftRows.map Grid.ofRows
private theorem box27686_21_gram142_left_eq : splitChild? row27686Orientation.signs box27686_21_gram142_run0 0 0 1 10 (137614187679671) false = box27686_21_gram142_left := by decide +kernel

private def box27686_21_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram142_run0 0 0 1 10 (137614187679671) true).map Grid.toRows)
private def box27686_21_gram142_right : Option (Grid 12) := box27686_21_gram142_rightRows.map Grid.ofRows
private theorem box27686_21_gram142_right_eq : splitChild? row27686Orientation.signs box27686_21_gram142_run0 0 0 1 10 (137614187679671) true = box27686_21_gram142_right := by decide +kernel

private def box27686_21_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram142_left.bind (run row27686Orientation.signs 10 0x73a88793a341987080a787a380a3a471a051a341))).map Grid.toRows)
private def box27686_21_gram143_run0 : Option (Grid 12) := box27686_21_gram143_run0Rows.map Grid.ofRows
private theorem box27686_21_gram143_run0_eq : (box27686_21_gram142_left.bind (run row27686Orientation.signs 10 0x73a88793a341987080a787a380a3a471a051a341)) = box27686_21_gram143_run0 := by decide +kernel

private theorem box27686_21_gram143_run : box27686_21_gram142_left.bind (run row27686Orientation.signs 10 0x73a88793a341987080a787a380a3a471a051a341) = box27686_21_gram143_run0 :=
  box27686_21_gram143_run0_eq

def box27686_21_gram143 : Tree 12 := .close 10 0x73a88793a341987080a787a380a3a471a051a341
private theorem box27686_21_gram143_checked : box27686_21_gram143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram142_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram143_run (by decide +kernel)

private def box27686_21_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram142_right.bind (run row27686Orientation.signs 29 0xb9a89853ba8185b985a795b69873b573b792b192b2818271b39891a587a387938193a9839873a321a970987087a380a39573a27375a1a351a051))).map Grid.toRows)
private def box27686_21_gram144_run0 : Option (Grid 12) := box27686_21_gram144_run0Rows.map Grid.ofRows
private theorem box27686_21_gram144_run0_eq : (box27686_21_gram142_right.bind (run row27686Orientation.signs 29 0xb9a89853ba8185b985a795b69873b573b792b192b2818271b39891a587a387938193a9839873a321a970987087a380a39573a27375a1a351a051)) = box27686_21_gram144_run0 := by decide +kernel

private theorem box27686_21_gram144_run : box27686_21_gram142_right.bind (run row27686Orientation.signs 29 0xb9a89853ba8185b985a795b69873b573b792b192b2818271b39891a587a387938193a9839873a321a970987087a380a39573a27375a1a351a051) = box27686_21_gram144_run0 :=
  box27686_21_gram144_run0_eq

def box27686_21_gram144 : Tree 12 := .close 29 0xb9a89853ba8185b985a795b69873b573b792b192b2818271b39891a587a387938193a9839873a321a970987087a380a39573a27375a1a351a051
private theorem box27686_21_gram144_checked : box27686_21_gram144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram142_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram144_run (by decide +kernel)

def box27686_21_gram142 : Tree 12 := .split 16 0xb1948793b4929870b29687a380a3967392739173a4714271a051a34197407130 1 10 (137614187679671) box27686_21_gram143 box27686_21_gram144
private theorem box27686_21_gram142_checked : box27686_21_gram142.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram141_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram142_run box27686_21_gram142_left_eq box27686_21_gram142_right_eq box27686_21_gram143_checked box27686_21_gram144_checked

private def box27686_21_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram141_right.bind (run row27686Orientation.signs 9 0xa175713232717531732171a5a17575a3a351))).map Grid.toRows)
private def box27686_21_gram145_run0 : Option (Grid 12) := box27686_21_gram145_run0Rows.map Grid.ofRows
private theorem box27686_21_gram145_run0_eq : (box27686_21_gram141_right.bind (run row27686Orientation.signs 9 0xa175713232717531732171a5a17575a3a351)) = box27686_21_gram145_run0 := by decide +kernel

private theorem box27686_21_gram145_run : box27686_21_gram141_right.bind (run row27686Orientation.signs 9 0xa175713232717531732171a5a17575a3a351) = box27686_21_gram145_run0 :=
  box27686_21_gram145_run0_eq

def box27686_21_gram145 : Tree 12 := .close 9 0xa175713232717531732171a5a17575a3a351
private theorem box27686_21_gram145_checked : box27686_21_gram145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram141_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram145_run (by decide +kernel)

def box27686_21_gram141 : Tree 12 := .split 51 0x4231703150314031b721732163215321713021303210b16590735263765376326132437170317321632197407130213063203210732153217021602121303210923121303210a974917450214370974092307130213032109574217354713271974170417531 1 10 (158827235205776) box27686_21_gram142 box27686_21_gram145
theorem box27686_21_gram141_checked : box27686_21_gram141.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram140_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram141_run box27686_21_gram141_left_eq box27686_21_gram141_right_eq box27686_21_gram142_checked box27686_21_gram145_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
