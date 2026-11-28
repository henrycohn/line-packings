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
private def box27686_26_gram1671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1651_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_26_gram1671_run0 : Option (Grid 12) := box27686_26_gram1671_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1671_run0_eq : (box27686_26_gram1651_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_26_gram1671_run0 := by decide +kernel

private theorem box27686_26_gram1671_run : box27686_26_gram1651_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_26_gram1671_run0 :=
  box27686_26_gram1671_run0_eq

private def box27686_26_gram1671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1671_run0 0 0 1 7 (-38946335238856) false).map Grid.toRows)
private def box27686_26_gram1671_left : Option (Grid 12) := box27686_26_gram1671_leftRows.map Grid.ofRows
private theorem box27686_26_gram1671_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1671_run0 0 0 1 7 (-38946335238856) false = box27686_26_gram1671_left := by decide +kernel

private def box27686_26_gram1671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1671_run0 0 0 1 7 (-38946335238856) true).map Grid.toRows)
private def box27686_26_gram1671_right : Option (Grid 12) := box27686_26_gram1671_rightRows.map Grid.ofRows
private theorem box27686_26_gram1671_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1671_run0 0 0 1 7 (-38946335238856) true = box27686_26_gram1671_right := by decide +kernel

private def box27686_26_gram1672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1671_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a471))).map Grid.toRows)
private def box27686_26_gram1672_run0 : Option (Grid 12) := box27686_26_gram1672_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1672_run0_eq : (box27686_26_gram1671_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a471)) = box27686_26_gram1672_run0 := by decide +kernel

private theorem box27686_26_gram1672_run : box27686_26_gram1671_left.bind (run row27686Orientation.signs 4 0x84a787a175a1a471) = box27686_26_gram1672_run0 :=
  box27686_26_gram1672_run0_eq

private def box27686_26_gram1672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1672_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1672_left : Option (Grid 12) := box27686_26_gram1672_leftRows.map Grid.ofRows
private theorem box27686_26_gram1672_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1672_run0 0 0 3 7 (96753532718449) false = box27686_26_gram1672_left := by decide +kernel

private def box27686_26_gram1672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1672_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1672_right : Option (Grid 12) := box27686_26_gram1672_rightRows.map Grid.ofRows
private theorem box27686_26_gram1672_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1672_run0 0 0 3 7 (96753532718449) true = box27686_26_gram1672_right := by decide +kernel

private def box27686_26_gram1673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1672_left.bind (run row27686Orientation.signs 14 0x637276536372984084a021738073327087a3a073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram1673_run0 : Option (Grid 12) := box27686_26_gram1673_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1673_run0_eq : (box27686_26_gram1672_left.bind (run row27686Orientation.signs 14 0x637276536372984084a021738073327087a3a073a072a37153717031)) = box27686_26_gram1673_run0 := by decide +kernel

private theorem box27686_26_gram1673_run : box27686_26_gram1672_left.bind (run row27686Orientation.signs 14 0x637276536372984084a021738073327087a3a073a072a37153717031) = box27686_26_gram1673_run0 :=
  box27686_26_gram1673_run0_eq

private def box27686_26_gram1673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1673_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1673_left : Option (Grid 12) := box27686_26_gram1673_leftRows.map Grid.ofRows
private theorem box27686_26_gram1673_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1673_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1673_left := by decide +kernel

private def box27686_26_gram1673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1673_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1673_right : Option (Grid 12) := box27686_26_gram1673_rightRows.map Grid.ofRows
private theorem box27686_26_gram1673_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1673_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1673_right := by decide +kernel

private def box27686_26_gram1674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1673_left.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b8967586756175978386217621984061a5a65376536352954184a084938573827352738073914363725371403121a043a787a3a273a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1674_run0 : Option (Grid 12) := box27686_26_gram1674_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1674_run0_eq : (box27686_26_gram1673_left.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b8967586756175978386217621984061a5a65376536352954184a084938573827352738073914363725371403121a043a787a3a273a073765375a154a1a471a371)) = box27686_26_gram1674_run0 := by decide +kernel

private def box27686_26_gram1674_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1674_run0.bind (run row27686Orientation.signs 7 0x409898b696758671762186b996b8))).map Grid.toRows)
private def box27686_26_gram1674_run32 : Option (Grid 12) := box27686_26_gram1674_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1674_run32_eq : (box27686_26_gram1674_run0.bind (run row27686Orientation.signs 7 0x409898b696758671762186b996b8)) = box27686_26_gram1674_run32 := by decide +kernel

private theorem box27686_26_gram1674_run : box27686_26_gram1673_left.bind (run row27686Orientation.signs 39 0x409898b696758671762186b996b8967586756175978386217621984061a5a65376536352954184a084938573827352738073914363725371403121a043a787a3a273a073765375a154a1a471a371) = box27686_26_gram1674_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x409898b696758671762186b996b8967586756175978386217621984061a5a65376536352954184a084938573827352738073914363725371403121a043a787a3a273a073765375a154a1a471a371 box27686_26_gram1674_run0_eq (box27686_26_gram1674_run32_eq)

def box27686_26_gram1674 : Tree 12 := .close 39 0x409898b696758671762186b996b8967586756175978386217621984061a5a65376536352954184a084938573827352738073914363725371403121a043a787a3a273a073765375a154a1a471a371
private theorem box27686_26_gram1674_checked : box27686_26_gram1674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1673_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1674_run (by decide +kernel)

private def box27686_26_gram1675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1673_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b896758675617598a395718621762121a0a940984061a59753a65376536352954185418493819397838573a2738273527391435371403143a732a787a3a07375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1675_run0 : Option (Grid 12) := box27686_26_gram1675_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1675_run0_eq : (box27686_26_gram1673_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b896758675617598a395718621762121a0a940984061a59753a65376536352954185418493819397838573a2738273527391435371403143a732a787a3a07375a154a1a471a371)) = box27686_26_gram1675_run0 := by decide +kernel

private def box27686_26_gram1675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1675_run0.bind (run row27686Orientation.signs 9 0x98b696758671762186b996b8967586756175))).map Grid.toRows)
private def box27686_26_gram1675_run32 : Option (Grid 12) := box27686_26_gram1675_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1675_run32_eq : (box27686_26_gram1675_run0.bind (run row27686Orientation.signs 9 0x98b696758671762186b996b8967586756175)) = box27686_26_gram1675_run32 := by decide +kernel

private theorem box27686_26_gram1675_run : box27686_26_gram1673_right.bind (run row27686Orientation.signs 41 0x98b696758671762186b996b896758675617598a395718621762121a0a940984061a59753a65376536352954185418493819397838573a2738273527391435371403143a732a787a3a07375a154a1a471a371) = box27686_26_gram1675_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696758671762186b996b896758675617598a395718621762121a0a940984061a59753a65376536352954185418493819397838573a2738273527391435371403143a732a787a3a07375a154a1a471a371 box27686_26_gram1675_run0_eq (box27686_26_gram1675_run32_eq)

def box27686_26_gram1675 : Tree 12 := .close 41 0x98b696758671762186b996b896758675617598a395718621762121a0a940984061a59753a65376536352954185418493819397838573a2738273527391435371403143a732a787a3a07375a154a1a471a371
private theorem box27686_26_gram1675_checked : box27686_26_gram1675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1673_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1675_run (by decide +kernel)

def box27686_26_gram1673 : Tree 12 := .split 14 0x637276536372984084a021738073327087a3a073a072a37153717031 1 10 (112569624499098) box27686_26_gram1674 box27686_26_gram1675
private theorem box27686_26_gram1673_checked : box27686_26_gram1673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1672_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1673_run box27686_26_gram1673_left_eq box27686_26_gram1673_right_eq box27686_26_gram1674_checked box27686_26_gram1675_checked

private def box27686_26_gram1676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1672_right.bind (run row27686Orientation.signs 14 0x98408073914384a0327043a732a787a3a0738073a072a37153717031))).map Grid.toRows)
private def box27686_26_gram1676_run0 : Option (Grid 12) := box27686_26_gram1676_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1676_run0_eq : (box27686_26_gram1672_right.bind (run row27686Orientation.signs 14 0x98408073914384a0327043a732a787a3a0738073a072a37153717031)) = box27686_26_gram1676_run0 := by decide +kernel

private theorem box27686_26_gram1676_run : box27686_26_gram1672_right.bind (run row27686Orientation.signs 14 0x98408073914384a0327043a732a787a3a0738073a072a37153717031) = box27686_26_gram1676_run0 :=
  box27686_26_gram1676_run0_eq

private def box27686_26_gram1676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1676_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1676_left : Option (Grid 12) := box27686_26_gram1676_leftRows.map Grid.ofRows
private theorem box27686_26_gram1676_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1676_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1676_left := by decide +kernel

private def box27686_26_gram1676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1676_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1676_right : Option (Grid 12) := box27686_26_gram1676_rightRows.map Grid.ofRows
private theorem box27686_26_gram1676_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1676_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1676_right := by decide +kernel

private def box27686_26_gram1677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1676_left.bind (run row27686Orientation.signs 15 0x6372765363727653637276536372984052735371403187a3a27375a1a371))).map Grid.toRows)
private def box27686_26_gram1677_run0 : Option (Grid 12) := box27686_26_gram1677_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1677_run0_eq : (box27686_26_gram1676_left.bind (run row27686Orientation.signs 15 0x6372765363727653637276536372984052735371403187a3a27375a1a371)) = box27686_26_gram1677_run0 := by decide +kernel

private theorem box27686_26_gram1677_run : box27686_26_gram1676_left.bind (run row27686Orientation.signs 15 0x6372765363727653637276536372984052735371403187a3a27375a1a371) = box27686_26_gram1677_run0 :=
  box27686_26_gram1677_run0_eq

private def box27686_26_gram1677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1677_run0 0 0 1 7 (-44578356807120) false).map Grid.toRows)
private def box27686_26_gram1677_left : Option (Grid 12) := box27686_26_gram1677_leftRows.map Grid.ofRows
private theorem box27686_26_gram1677_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1677_run0 0 0 1 7 (-44578356807120) false = box27686_26_gram1677_left := by decide +kernel

private def box27686_26_gram1677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1677_run0 0 0 1 7 (-44578356807120) true).map Grid.toRows)
private def box27686_26_gram1677_right : Option (Grid 12) := box27686_26_gram1677_rightRows.map Grid.ofRows
private theorem box27686_26_gram1677_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1677_run0 0 0 1 7 (-44578356807120) true = box27686_26_gram1677_right := by decide +kernel

private def box27686_26_gram1678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1677_left.bind (run row27686Orientation.signs 27 0x98b69675867597838573984397419541762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1678_run0 : Option (Grid 12) := box27686_26_gram1678_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1678_run0_eq : (box27686_26_gram1677_left.bind (run row27686Orientation.signs 27 0x98b69675867597838573984397419541762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031)) = box27686_26_gram1678_run0 := by decide +kernel

private theorem box27686_26_gram1678_run : box27686_26_gram1677_left.bind (run row27686Orientation.signs 27 0x98b69675867597838573984397419541762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031) = box27686_26_gram1678_run0 :=
  box27686_26_gram1678_run0_eq

def box27686_26_gram1678 : Tree 12 := .close 27 0x98b69675867597838573984397419541762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031
private theorem box27686_26_gram1678_checked : box27686_26_gram1678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1677_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1678_run (by decide +kernel)

private def box27686_26_gram1679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1677_right.bind (run row27686Orientation.signs 31 0x409898b69675867597838573807398439043537195414031762184a021a0213061a587a3a0738073a6539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_26_gram1679_run0 : Option (Grid 12) := box27686_26_gram1679_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1679_run0_eq : (box27686_26_gram1677_right.bind (run row27686Orientation.signs 31 0x409898b69675867597838573807398439043537195414031762184a021a0213061a587a3a0738073a6539143a072635275a1a4715471a371537143717031)) = box27686_26_gram1679_run0 := by decide +kernel

private theorem box27686_26_gram1679_run : box27686_26_gram1677_right.bind (run row27686Orientation.signs 31 0x409898b69675867597838573807398439043537195414031762184a021a0213061a587a3a0738073a6539143a072635275a1a4715471a371537143717031) = box27686_26_gram1679_run0 :=
  box27686_26_gram1679_run0_eq

def box27686_26_gram1679 : Tree 12 := .close 31 0x409898b69675867597838573807398439043537195414031762184a021a0213061a587a3a0738073a6539143a072635275a1a4715471a371537143717031
private theorem box27686_26_gram1679_checked : box27686_26_gram1679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1677_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1679_run (by decide +kernel)

def box27686_26_gram1677 : Tree 12 := .split 15 0x6372765363727653637276536372984052735371403187a3a27375a1a371 1 7 (-44578356807120) box27686_26_gram1678 box27686_26_gram1679
private theorem box27686_26_gram1677_checked : box27686_26_gram1677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1676_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1677_run box27686_26_gram1677_left_eq box27686_26_gram1677_right_eq box27686_26_gram1678_checked box27686_26_gram1679_checked

private def box27686_26_gram1680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1676_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b89675867561759783957186217621984061a5a6537653635284a082a084938573a2735273807391436372537195414031213043a732a787a3a0737653637275a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram1680_run0 : Option (Grid 12) := box27686_26_gram1680_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1680_run0_eq : (box27686_26_gram1676_right.bind (run row27686Orientation.signs 32 0x98b696758671762186b996b89675867561759783957186217621984061a5a6537653635284a082a084938573a2735273807391436372537195414031213043a732a787a3a0737653637275a154a1a471a371)) = box27686_26_gram1680_run0 := by decide +kernel

private def box27686_26_gram1680_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1680_run0.bind (run row27686Orientation.signs 9 0x98b696758671762186b996b8967586756175))).map Grid.toRows)
private def box27686_26_gram1680_run32 : Option (Grid 12) := box27686_26_gram1680_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1680_run32_eq : (box27686_26_gram1680_run0.bind (run row27686Orientation.signs 9 0x98b696758671762186b996b8967586756175)) = box27686_26_gram1680_run32 := by decide +kernel

private theorem box27686_26_gram1680_run : box27686_26_gram1676_right.bind (run row27686Orientation.signs 41 0x98b696758671762186b996b89675867561759783957186217621984061a5a6537653635284a082a084938573a2735273807391436372537195414031213043a732a787a3a0737653637275a154a1a471a371) = box27686_26_gram1680_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b696758671762186b996b89675867561759783957186217621984061a5a6537653635284a082a084938573a2735273807391436372537195414031213043a732a787a3a0737653637275a154a1a471a371 box27686_26_gram1680_run0_eq (box27686_26_gram1680_run32_eq)

def box27686_26_gram1680 : Tree 12 := .close 41 0x98b696758671762186b996b89675867561759783957186217621984061a5a6537653635284a082a084938573a2735273807391436372537195414031213043a732a787a3a0737653637275a154a1a471a371
private theorem box27686_26_gram1680_checked : box27686_26_gram1680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1676_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1680_run (by decide +kernel)

def box27686_26_gram1676 : Tree 12 := .split 14 0x98408073914384a0327043a732a787a3a0738073a072a37153717031 1 10 (112569624499098) box27686_26_gram1677 box27686_26_gram1680
private theorem box27686_26_gram1676_checked : box27686_26_gram1676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1672_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1676_run box27686_26_gram1676_left_eq box27686_26_gram1676_right_eq box27686_26_gram1677_checked box27686_26_gram1680_checked

def box27686_26_gram1672 : Tree 12 := .split 4 0x84a787a175a1a471 3 7 (96753532718449) box27686_26_gram1673 box27686_26_gram1676
private theorem box27686_26_gram1672_checked : box27686_26_gram1672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1671_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1672_run box27686_26_gram1672_left_eq box27686_26_gram1672_right_eq box27686_26_gram1673_checked box27686_26_gram1676_checked

private def box27686_26_gram1681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1671_right.bind (run row27686Orientation.signs 3 0x75a184715471))).map Grid.toRows)
private def box27686_26_gram1681_run0 : Option (Grid 12) := box27686_26_gram1681_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1681_run0_eq : (box27686_26_gram1671_right.bind (run row27686Orientation.signs 3 0x75a184715471)) = box27686_26_gram1681_run0 := by decide +kernel

private theorem box27686_26_gram1681_run : box27686_26_gram1671_right.bind (run row27686Orientation.signs 3 0x75a184715471) = box27686_26_gram1681_run0 :=
  box27686_26_gram1681_run0_eq

private def box27686_26_gram1681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1681_run0 0 0 3 7 (96753532718449) false).map Grid.toRows)
private def box27686_26_gram1681_left : Option (Grid 12) := box27686_26_gram1681_leftRows.map Grid.ofRows
private theorem box27686_26_gram1681_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1681_run0 0 0 3 7 (96753532718449) false = box27686_26_gram1681_left := by decide +kernel

private def box27686_26_gram1681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1681_run0 0 0 3 7 (96753532718449) true).map Grid.toRows)
private def box27686_26_gram1681_right : Option (Grid 12) := box27686_26_gram1681_rightRows.map Grid.ofRows
private theorem box27686_26_gram1681_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1681_run0 0 0 3 7 (96753532718449) true = box27686_26_gram1681_right := by decide +kernel

private def box27686_26_gram1682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1681_left.bind (run row27686Orientation.signs 13 0x40516320217350a1327032a787a35073a0726072a37153717031))).map Grid.toRows)
private def box27686_26_gram1682_run0 : Option (Grid 12) := box27686_26_gram1682_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1682_run0_eq : (box27686_26_gram1681_left.bind (run row27686Orientation.signs 13 0x40516320217350a1327032a787a35073a0726072a37153717031)) = box27686_26_gram1682_run0 := by decide +kernel

private theorem box27686_26_gram1682_run : box27686_26_gram1681_left.bind (run row27686Orientation.signs 13 0x40516320217350a1327032a787a35073a0726072a37153717031) = box27686_26_gram1682_run0 :=
  box27686_26_gram1682_run0_eq

private def box27686_26_gram1682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1682_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1682_left : Option (Grid 12) := box27686_26_gram1682_leftRows.map Grid.ofRows
private theorem box27686_26_gram1682_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1682_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1682_left := by decide +kernel

private def box27686_26_gram1682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1682_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1682_right : Option (Grid 12) := box27686_26_gram1682_rightRows.map Grid.ofRows
private theorem box27686_26_gram1682_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1682_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1682_right := by decide +kernel

private def box27686_26_gram1683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1682_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a185a14051954150318621762184a0984061a58073a6537653914363525371405184a043a721a787a3a273827352738173a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1683_run0 : Option (Grid 12) := box27686_26_gram1683_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1683_run0_eq : (box27686_26_gram1682_left.bind (run row27686Orientation.signs 32 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a185a14051954150318621762184a0984061a58073a6537653914363525371405184a043a721a787a3a273827352738173a073807387a175a154a150a1a471a371)) = box27686_26_gram1683_run0 := by decide +kernel

private def box27686_26_gram1683_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1683_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a1))).map Grid.toRows)
private def box27686_26_gram1683_run32 : Option (Grid 12) := box27686_26_gram1683_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1683_run32_eq : (box27686_26_gram1683_run0.bind (run row27686Orientation.signs 19 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a1)) = box27686_26_gram1683_run32 := by decide +kernel

private theorem box27686_26_gram1683_run : box27686_26_gram1682_left.bind (run row27686Orientation.signs 51 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a185a14051954150318621762184a0984061a58073a6537653914363525371405184a043a721a787a3a273827352738173a073807387a175a154a150a1a471a371) = box27686_26_gram1683_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a185a14051954150318621762184a0984061a58073a6537653914363525371405184a043a721a787a3a273827352738173a073807387a175a154a150a1a471a371 box27686_26_gram1683_run0_eq (box27686_26_gram1683_run32_eq)

def box27686_26_gram1683 : Tree 12 := .close 51 0x826186b996b898b696756175817387a186717621984096b886756175978385738173975387a185a14051954150318621762184a0984061a58073a6537653914363525371405184a043a721a787a3a273827352738173a073807387a175a154a150a1a471a371
private theorem box27686_26_gram1683_checked : box27686_26_gram1683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1682_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1683_run (by decide +kernel)

private def box27686_26_gram1684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1682_right.bind (run row27686Orientation.signs 32 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a0984097402130861021a761a5a27381738073a65376539143635287a152a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1684_run0 : Option (Grid 12) := box27686_26_gram1684_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1684_run0_eq : (box27686_26_gram1682_right.bind (run row27686Orientation.signs 32 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a0984097402130861021a761a5a27381738073a65376539143635287a152a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371)) = box27686_26_gram1684_run0 := by decide +kernel

private def box27686_26_gram1684_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1684_run0.bind (run row27686Orientation.signs 26 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a09840974021308610))).map Grid.toRows)
private def box27686_26_gram1684_run32 : Option (Grid 12) := box27686_26_gram1684_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1684_run32_eq : (box27686_26_gram1684_run0.bind (run row27686Orientation.signs 26 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a09840974021308610)) = box27686_26_gram1684_run32 := by decide +kernel

private theorem box27686_26_gram1684_run : box27686_26_gram1682_right.bind (run row27686Orientation.signs 58 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a0984097402130861021a761a5a27381738073a65376539143635287a152a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371) = box27686_26_gram1684_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a0984097402130861021a761a5a27381738073a65376539143635287a152a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371 box27686_26_gram1684_run0_eq (box27686_26_gram1684_run32_eq)

def box27686_26_gram1684 : Tree 12 := .close 58 0x60828072607276816081867182617621213086b996b898b696758675617585738273975395418541762132a0984097402130861021a761a5a27381738073a65376539143635287a152a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371
private theorem box27686_26_gram1684_checked : box27686_26_gram1684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1682_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1684_run (by decide +kernel)

def box27686_26_gram1682 : Tree 12 := .split 13 0x40516320217350a1327032a787a35073a0726072a37153717031 1 10 (112569624499098) box27686_26_gram1683 box27686_26_gram1684
private theorem box27686_26_gram1682_checked : box27686_26_gram1682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1681_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1682_run box27686_26_gram1682_left_eq box27686_26_gram1682_right_eq box27686_26_gram1683_checked box27686_26_gram1684_checked

private def box27686_26_gram1685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1681_right.bind (run row27686Orientation.signs 16 0x2130632052732173807340515031327032a787a35073a0726072a37153717031))).map Grid.toRows)
private def box27686_26_gram1685_run0 : Option (Grid 12) := box27686_26_gram1685_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1685_run0_eq : (box27686_26_gram1681_right.bind (run row27686Orientation.signs 16 0x2130632052732173807340515031327032a787a35073a0726072a37153717031)) = box27686_26_gram1685_run0 := by decide +kernel

private theorem box27686_26_gram1685_run : box27686_26_gram1681_right.bind (run row27686Orientation.signs 16 0x2130632052732173807340515031327032a787a35073a0726072a37153717031) = box27686_26_gram1685_run0 :=
  box27686_26_gram1685_run0_eq

private def box27686_26_gram1685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1685_run0 0 0 1 10 (112569624499098) false).map Grid.toRows)
private def box27686_26_gram1685_left : Option (Grid 12) := box27686_26_gram1685_leftRows.map Grid.ofRows
private theorem box27686_26_gram1685_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1685_run0 0 0 1 10 (112569624499098) false = box27686_26_gram1685_left := by decide +kernel

private def box27686_26_gram1685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1685_run0 0 0 1 10 (112569624499098) true).map Grid.toRows)
private def box27686_26_gram1685_right : Option (Grid 12) := box27686_26_gram1685_rightRows.map Grid.ofRows
private theorem box27686_26_gram1685_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1685_run0 0 0 1 10 (112569624499098) true = box27686_26_gram1685_right := by decide +kernel

private def box27686_26_gram1686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1685_left.bind (run row27686Orientation.signs 27 0x86b996b898b696759753867195417621984061759143762184a043a721a761a587a3a273a073a6537653635275a154a152a1a471a371))).map Grid.toRows)
private def box27686_26_gram1686_run0 : Option (Grid 12) := box27686_26_gram1686_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1686_run0_eq : (box27686_26_gram1685_left.bind (run row27686Orientation.signs 27 0x86b996b898b696759753867195417621984061759143762184a043a721a761a587a3a273a073a6537653635275a154a152a1a471a371)) = box27686_26_gram1686_run0 := by decide +kernel

private theorem box27686_26_gram1686_run : box27686_26_gram1685_left.bind (run row27686Orientation.signs 27 0x86b996b898b696759753867195417621984061759143762184a043a721a761a587a3a273a073a6537653635275a154a152a1a471a371) = box27686_26_gram1686_run0 :=
  box27686_26_gram1686_run0_eq

def box27686_26_gram1686 : Tree 12 := .close 27 0x86b996b898b696759753867195417621984061759143762184a043a721a761a587a3a273a073a6537653635275a154a152a1a471a371
private theorem box27686_26_gram1686_checked : box27686_26_gram1686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1685_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1686_run (by decide +kernel)

private def box27686_26_gram1687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1685_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586758573975387a19541854176219840974021308610321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a07375a154a150a1a471a371))).map Grid.toRows)
private def box27686_26_gram1687_run0 : Option (Grid 12) := box27686_26_gram1687_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1687_run0_eq : (box27686_26_gram1685_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967586758573975387a19541854176219840974021308610321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a07375a154a150a1a471a371)) = box27686_26_gram1687_run0 := by decide +kernel

private def box27686_26_gram1687_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1687_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967586758573975387a195418541))).map Grid.toRows)
private def box27686_26_gram1687_run32 : Option (Grid 12) := box27686_26_gram1687_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1687_run32_eq : (box27686_26_gram1687_run0.bind (run row27686Orientation.signs 10 0x86b996b898b6967586758573975387a195418541)) = box27686_26_gram1687_run32 := by decide +kernel

private theorem box27686_26_gram1687_run : box27686_26_gram1685_right.bind (run row27686Orientation.signs 42 0x86b996b898b6967586758573975387a19541854176219840974021308610321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a07375a154a150a1a471a371) = box27686_26_gram1687_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b6967586758573975387a19541854176219840974021308610321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a07375a154a150a1a471a371 box27686_26_gram1687_run0_eq (box27686_26_gram1687_run32_eq)

def box27686_26_gram1687 : Tree 12 := .close 42 0x86b996b898b6967586758573975387a19541854176219840974021308610321021a761a581738073a6539143635252a15371a271405184a032a0213043a732a721a787a3a2735273a07375a154a150a1a471a371
private theorem box27686_26_gram1687_checked : box27686_26_gram1687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1685_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1687_run (by decide +kernel)

def box27686_26_gram1685 : Tree 12 := .split 16 0x2130632052732173807340515031327032a787a35073a0726072a37153717031 1 10 (112569624499098) box27686_26_gram1686 box27686_26_gram1687
private theorem box27686_26_gram1685_checked : box27686_26_gram1685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1681_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1685_run box27686_26_gram1685_left_eq box27686_26_gram1685_right_eq box27686_26_gram1686_checked box27686_26_gram1687_checked

def box27686_26_gram1681 : Tree 12 := .split 3 0x75a184715471 3 7 (96753532718449) box27686_26_gram1682 box27686_26_gram1685
private theorem box27686_26_gram1681_checked : box27686_26_gram1681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1671_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1681_run box27686_26_gram1681_left_eq box27686_26_gram1681_right_eq box27686_26_gram1682_checked box27686_26_gram1685_checked

def box27686_26_gram1671 : Tree 12 := .split 1 0x54a1 1 7 (-38946335238856) box27686_26_gram1672 box27686_26_gram1681
theorem box27686_26_gram1671_checked : box27686_26_gram1671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1651_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1671_run box27686_26_gram1671_left_eq box27686_26_gram1671_right_eq box27686_26_gram1672_checked box27686_26_gram1681_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
