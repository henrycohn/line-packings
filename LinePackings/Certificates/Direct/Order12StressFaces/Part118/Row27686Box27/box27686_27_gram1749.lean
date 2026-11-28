module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1729_right.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_27_gram1749_run0 : Option (Grid 12) := box27686_27_gram1749_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1749_run0_eq : (box27686_27_gram1729_right.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_27_gram1749_run0 := by decide +kernel

private theorem box27686_27_gram1749_run : box27686_27_gram1729_right.bind (run row27686Orientation.signs 1 0x54a1) = box27686_27_gram1749_run0 :=
  box27686_27_gram1749_run0_eq

private def box27686_27_gram1749_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1749_run0 0 0 1 7 (-39416545444152) false).map Grid.toRows)
private def box27686_27_gram1749_left : Option (Grid 12) := box27686_27_gram1749_leftRows.map Grid.ofRows
private theorem box27686_27_gram1749_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1749_run0 0 0 1 7 (-39416545444152) false = box27686_27_gram1749_left := by decide +kernel

private def box27686_27_gram1749_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1749_run0 0 0 1 7 (-39416545444152) true).map Grid.toRows)
private def box27686_27_gram1749_right : Option (Grid 12) := box27686_27_gram1749_rightRows.map Grid.ofRows
private theorem box27686_27_gram1749_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1749_run0 0 0 1 7 (-39416545444152) true = box27686_27_gram1749_right := by decide +kernel

private def box27686_27_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1749_left.bind (run row27686Orientation.signs 6 0x43a7507375a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1750_run0 : Option (Grid 12) := box27686_27_gram1750_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1750_run0_eq : (box27686_27_gram1749_left.bind (run row27686Orientation.signs 6 0x43a7507375a1a471a3717031)) = box27686_27_gram1750_run0 := by decide +kernel

private theorem box27686_27_gram1750_run : box27686_27_gram1749_left.bind (run row27686Orientation.signs 6 0x43a7507375a1a471a3717031) = box27686_27_gram1750_run0 :=
  box27686_27_gram1750_run0_eq

private def box27686_27_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1750_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1750_left : Option (Grid 12) := box27686_27_gram1750_leftRows.map Grid.ofRows
private theorem box27686_27_gram1750_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1750_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1750_left := by decide +kernel

private def box27686_27_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1750_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1750_right : Option (Grid 12) := box27686_27_gram1750_rightRows.map Grid.ofRows
private theorem box27686_27_gram1750_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1750_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1750_right := by decide +kernel

private def box27686_27_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1750_left.bind (run row27686Orientation.signs 20 0x63727653637276536372984084a080734031327087a384932173a073a072a3715371437170313270))).map Grid.toRows)
private def box27686_27_gram1751_run0 : Option (Grid 12) := box27686_27_gram1751_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1751_run0_eq : (box27686_27_gram1750_left.bind (run row27686Orientation.signs 20 0x63727653637276536372984084a080734031327087a384932173a073a072a3715371437170313270)) = box27686_27_gram1751_run0 := by decide +kernel

private theorem box27686_27_gram1751_run : box27686_27_gram1750_left.bind (run row27686Orientation.signs 20 0x63727653637276536372984084a080734031327087a384932173a073a072a3715371437170313270) = box27686_27_gram1751_run0 :=
  box27686_27_gram1751_run0_eq

private def box27686_27_gram1751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1751_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1751_left : Option (Grid 12) := box27686_27_gram1751_leftRows.map Grid.ofRows
private theorem box27686_27_gram1751_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1751_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1751_left := by decide +kernel

private def box27686_27_gram1751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1751_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1751_right : Option (Grid 12) := box27686_27_gram1751_rightRows.map Grid.ofRows
private theorem box27686_27_gram1751_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1751_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1751_right := by decide +kernel

private def box27686_27_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1751_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b86175978386217621984061a5a653765363529571954184a082a084938193978382735273807391436372537121a043a787a3a273a073765375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1752_run0 : Option (Grid 12) := box27686_27_gram1752_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1752_run0_eq : (box27686_27_gram1751_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758671762196b86175978386217621984061a5a653765363529571954184a082a084938193978382735273807391436372537121a043a787a3a273a073765375a154a1a471a371)) = box27686_27_gram1752_run0 := by decide +kernel

private def box27686_27_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1752_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696758671762196b8))).map Grid.toRows)
private def box27686_27_gram1752_run32 : Option (Grid 12) := box27686_27_gram1752_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1752_run32_eq : (box27686_27_gram1752_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696758671762196b8)) = box27686_27_gram1752_run32 := by decide +kernel

private theorem box27686_27_gram1752_run : box27686_27_gram1751_left.bind (run row27686Orientation.signs 39 0x86b996b898b696758671762196b86175978386217621984061a5a653765363529571954184a082a084938193978382735273807391436372537121a043a787a3a273a073765375a154a1a471a371) = box27686_27_gram1752_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696758671762196b86175978386217621984061a5a653765363529571954184a082a084938193978382735273807391436372537121a043a787a3a273a073765375a154a1a471a371 box27686_27_gram1752_run0_eq (box27686_27_gram1752_run32_eq)

def box27686_27_gram1752 : Tree 12 := .close 39 0x86b996b898b696758671762196b86175978386217621984061a5a653765363529571954184a082a084938193978382735273807391436372537121a043a787a3a273a073765375a154a1a471a371
private theorem box27686_27_gram1752_checked : box27686_27_gram1752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1751_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1752_run (by decide +kernel)

private def box27686_27_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1751_right.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b896758675617598a395718621762184a021a0a94061a59753a65376536352a05195415031819397838573a273827352739143537143a732a787a375a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1753_run0 : Option (Grid 12) := box27686_27_gram1753_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1753_run0_eq : (box27686_27_gram1751_right.bind (run row27686Orientation.signs 32 0x409898b696758671762186b996b896758675617598a395718621762184a021a0a94061a59753a65376536352a05195415031819397838573a273827352739143537143a732a787a375a154a1a471a371)) = box27686_27_gram1753_run0 := by decide +kernel

private def box27686_27_gram1753_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1753_run0.bind (run row27686Orientation.signs 8 0x409898b696758671762186b996b89675))).map Grid.toRows)
private def box27686_27_gram1753_run32 : Option (Grid 12) := box27686_27_gram1753_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1753_run32_eq : (box27686_27_gram1753_run0.bind (run row27686Orientation.signs 8 0x409898b696758671762186b996b89675)) = box27686_27_gram1753_run32 := by decide +kernel

private theorem box27686_27_gram1753_run : box27686_27_gram1751_right.bind (run row27686Orientation.signs 40 0x409898b696758671762186b996b896758675617598a395718621762184a021a0a94061a59753a65376536352a05195415031819397838573a273827352739143537143a732a787a375a154a1a471a371) = box27686_27_gram1753_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x409898b696758671762186b996b896758675617598a395718621762184a021a0a94061a59753a65376536352a05195415031819397838573a273827352739143537143a732a787a375a154a1a471a371 box27686_27_gram1753_run0_eq (box27686_27_gram1753_run32_eq)

def box27686_27_gram1753 : Tree 12 := .close 40 0x409898b696758671762186b996b896758675617598a395718621762184a021a0a94061a59753a65376536352a05195415031819397838573a273827352739143537143a732a787a375a154a1a471a371
private theorem box27686_27_gram1753_checked : box27686_27_gram1753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1751_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1753_run (by decide +kernel)

def box27686_27_gram1751 : Tree 12 := .split 20 0x63727653637276536372984084a080734031327087a384932173a073a072a3715371437170313270 1 10 (112947225877595) box27686_27_gram1752 box27686_27_gram1753
private theorem box27686_27_gram1751_checked : box27686_27_gram1751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1750_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1751_run box27686_27_gram1751_left_eq box27686_27_gram1751_right_eq box27686_27_gram1752_checked box27686_27_gram1753_checked

private def box27686_27_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1750_right.bind (run row27686Orientation.signs 9 0x7653327032a791436372a072a37170313270))).map Grid.toRows)
private def box27686_27_gram1754_run0 : Option (Grid 12) := box27686_27_gram1754_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1754_run0_eq : (box27686_27_gram1750_right.bind (run row27686Orientation.signs 9 0x7653327032a791436372a072a37170313270)) = box27686_27_gram1754_run0 := by decide +kernel

private theorem box27686_27_gram1754_run : box27686_27_gram1750_right.bind (run row27686Orientation.signs 9 0x7653327032a791436372a072a37170313270) = box27686_27_gram1754_run0 :=
  box27686_27_gram1754_run0_eq

private def box27686_27_gram1754_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1754_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1754_left : Option (Grid 12) := box27686_27_gram1754_leftRows.map Grid.ofRows
private theorem box27686_27_gram1754_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1754_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1754_left := by decide +kernel

private def box27686_27_gram1754_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1754_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1754_right : Option (Grid 12) := box27686_27_gram1754_rightRows.map Grid.ofRows
private theorem box27686_27_gram1754_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1754_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1754_right := by decide +kernel

private def box27686_27_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1754_left.bind (run row27686Orientation.signs 20 0x63727653637298407653637284a084935273807376535371403143a787a3a273a073637275a1a471))).map Grid.toRows)
private def box27686_27_gram1755_run0 : Option (Grid 12) := box27686_27_gram1755_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1755_run0_eq : (box27686_27_gram1754_left.bind (run row27686Orientation.signs 20 0x63727653637298407653637284a084935273807376535371403143a787a3a273a073637275a1a471)) = box27686_27_gram1755_run0 := by decide +kernel

private theorem box27686_27_gram1755_run : box27686_27_gram1754_left.bind (run row27686Orientation.signs 20 0x63727653637298407653637284a084935273807376535371403143a787a3a273a073637275a1a471) = box27686_27_gram1755_run0 :=
  box27686_27_gram1755_run0_eq

private def box27686_27_gram1755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1755_run0 0 0 1 7 (-45009775797126) false).map Grid.toRows)
private def box27686_27_gram1755_left : Option (Grid 12) := box27686_27_gram1755_leftRows.map Grid.ofRows
private theorem box27686_27_gram1755_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1755_run0 0 0 1 7 (-45009775797126) false = box27686_27_gram1755_left := by decide +kernel

private def box27686_27_gram1755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1755_run0 0 0 1 7 (-45009775797126) true).map Grid.toRows)
private def box27686_27_gram1755_right : Option (Grid 12) := box27686_27_gram1755_rightRows.map Grid.ofRows
private theorem box27686_27_gram1755_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1755_run0 0 0 1 7 (-45009775797126) true = box27686_27_gram1755_right := by decide +kernel

private def box27686_27_gram1756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1755_left.bind (run row27686Orientation.signs 31 0x409898b69675867584939783857380739843904395414031762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram1756_run0 : Option (Grid 12) := box27686_27_gram1756_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1756_run0_eq : (box27686_27_gram1755_left.bind (run row27686Orientation.signs 31 0x409898b69675867584939783857380739843904395414031762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031)) = box27686_27_gram1756_run0 := by decide +kernel

private theorem box27686_27_gram1756_run : box27686_27_gram1755_left.bind (run row27686Orientation.signs 31 0x409898b69675867584939783857380739843904395414031762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031) = box27686_27_gram1756_run0 :=
  box27686_27_gram1756_run0_eq

def box27686_27_gram1756 : Tree 12 := .close 31 0x409898b69675867584939783857380739843904395414031762184a021a061a587a32173a0738073a6539143a072635275a1a4715471a371537143717031
private theorem box27686_27_gram1756_checked : box27686_27_gram1756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1755_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1756_run (by decide +kernel)

private def box27686_27_gram1757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1755_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696758675637597838673857398439541762184a021a0213061a587a3a073a6539143a072635275a15471a3716371537143717031))).map Grid.toRows)
private def box27686_27_gram1757_run0 : Option (Grid 12) := box27686_27_gram1757_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1757_run0_eq : (box27686_27_gram1755_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696758675637597838673857398439541762184a021a0213061a587a3a073a6539143a072635275a15471a3716371537143717031)) = box27686_27_gram1757_run0 := by decide +kernel

private theorem box27686_27_gram1757_run : box27686_27_gram1755_right.bind (run row27686Orientation.signs 30 0x63b996b8b39898b696758675637597838673857398439541762184a021a0213061a587a3a073a6539143a072635275a15471a3716371537143717031) = box27686_27_gram1757_run0 :=
  box27686_27_gram1757_run0_eq

def box27686_27_gram1757 : Tree 12 := .close 30 0x63b996b8b39898b696758675637597838673857398439541762184a021a0213061a587a3a073a6539143a072635275a15471a3716371537143717031
private theorem box27686_27_gram1757_checked : box27686_27_gram1757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1755_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1757_run (by decide +kernel)

def box27686_27_gram1755 : Tree 12 := .split 20 0x63727653637298407653637284a084935273807376535371403143a787a3a273a073637275a1a471 1 7 (-45009775797126) box27686_27_gram1756 box27686_27_gram1757
private theorem box27686_27_gram1755_checked : box27686_27_gram1755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1754_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1755_run box27686_27_gram1755_left_eq box27686_27_gram1755_right_eq box27686_27_gram1756_checked box27686_27_gram1757_checked

private def box27686_27_gram1758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1754_right.bind (run row27686Orientation.signs 32 0x96b898b696758671762186b996b896758675617597838621762182a0984061a5a65376536352957184a084938573a27352738073975391436372537195414031213043a732a787a3a0737653637275a154a1a471a371))).map Grid.toRows)
private def box27686_27_gram1758_run0 : Option (Grid 12) := box27686_27_gram1758_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1758_run0_eq : (box27686_27_gram1754_right.bind (run row27686Orientation.signs 32 0x96b898b696758671762186b996b896758675617597838621762182a0984061a5a65376536352957184a084938573a27352738073975391436372537195414031213043a732a787a3a0737653637275a154a1a471a371)) = box27686_27_gram1758_run0 := by decide +kernel

private def box27686_27_gram1758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1758_run0.bind (run row27686Orientation.signs 11 0x96b898b696758671762186b996b89675867561759783))).map Grid.toRows)
private def box27686_27_gram1758_run32 : Option (Grid 12) := box27686_27_gram1758_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1758_run32_eq : (box27686_27_gram1758_run0.bind (run row27686Orientation.signs 11 0x96b898b696758671762186b996b89675867561759783)) = box27686_27_gram1758_run32 := by decide +kernel

private theorem box27686_27_gram1758_run : box27686_27_gram1754_right.bind (run row27686Orientation.signs 43 0x96b898b696758671762186b996b896758675617597838621762182a0984061a5a65376536352957184a084938573a27352738073975391436372537195414031213043a732a787a3a0737653637275a154a1a471a371) = box27686_27_gram1758_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b696758671762186b996b896758675617597838621762182a0984061a5a65376536352957184a084938573a27352738073975391436372537195414031213043a732a787a3a0737653637275a154a1a471a371 box27686_27_gram1758_run0_eq (box27686_27_gram1758_run32_eq)

def box27686_27_gram1758 : Tree 12 := .close 43 0x96b898b696758671762186b996b896758675617597838621762182a0984061a5a65376536352957184a084938573a27352738073975391436372537195414031213043a732a787a3a0737653637275a154a1a471a371
private theorem box27686_27_gram1758_checked : box27686_27_gram1758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1754_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1758_run (by decide +kernel)

def box27686_27_gram1754 : Tree 12 := .split 9 0x7653327032a791436372a072a37170313270 1 10 (112947225877595) box27686_27_gram1755 box27686_27_gram1758
private theorem box27686_27_gram1754_checked : box27686_27_gram1754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1750_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1754_run box27686_27_gram1754_left_eq box27686_27_gram1754_right_eq box27686_27_gram1755_checked box27686_27_gram1758_checked

def box27686_27_gram1750 : Tree 12 := .split 6 0x43a7507375a1a471a3717031 3 7 (97080175932041) box27686_27_gram1751 box27686_27_gram1754
private theorem box27686_27_gram1750_checked : box27686_27_gram1750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1749_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1750_run box27686_27_gram1750_left_eq box27686_27_gram1750_right_eq box27686_27_gram1751_checked box27686_27_gram1754_checked

private def box27686_27_gram1759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1749_right.bind (run row27686Orientation.signs 5 0x507375a1847154717031))).map Grid.toRows)
private def box27686_27_gram1759_run0 : Option (Grid 12) := box27686_27_gram1759_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1759_run0_eq : (box27686_27_gram1749_right.bind (run row27686Orientation.signs 5 0x507375a1847154717031)) = box27686_27_gram1759_run0 := by decide +kernel

private theorem box27686_27_gram1759_run : box27686_27_gram1749_right.bind (run row27686Orientation.signs 5 0x507375a1847154717031) = box27686_27_gram1759_run0 :=
  box27686_27_gram1759_run0_eq

private def box27686_27_gram1759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1759_run0 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1759_left : Option (Grid 12) := box27686_27_gram1759_leftRows.map Grid.ofRows
private theorem box27686_27_gram1759_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1759_run0 0 0 3 7 (97080175932041) false = box27686_27_gram1759_left := by decide +kernel

private def box27686_27_gram1759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1759_run0 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1759_right : Option (Grid 12) := box27686_27_gram1759_rightRows.map Grid.ofRows
private theorem box27686_27_gram1759_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1759_run0 0 0 3 7 (97080175932041) true = box27686_27_gram1759_right := by decide +kernel

private def box27686_27_gram1760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1759_left.bind (run row27686Orientation.signs 15 0x8173217387a1405150313270632032a787a3a0726072a371537170313270))).map Grid.toRows)
private def box27686_27_gram1760_run0 : Option (Grid 12) := box27686_27_gram1760_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1760_run0_eq : (box27686_27_gram1759_left.bind (run row27686Orientation.signs 15 0x8173217387a1405150313270632032a787a3a0726072a371537170313270)) = box27686_27_gram1760_run0 := by decide +kernel

private theorem box27686_27_gram1760_run : box27686_27_gram1759_left.bind (run row27686Orientation.signs 15 0x8173217387a1405150313270632032a787a3a0726072a371537170313270) = box27686_27_gram1760_run0 :=
  box27686_27_gram1760_run0_eq

private def box27686_27_gram1760_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1760_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1760_left : Option (Grid 12) := box27686_27_gram1760_leftRows.map Grid.ofRows
private theorem box27686_27_gram1760_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1760_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1760_left := by decide +kernel

private def box27686_27_gram1760_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1760_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1760_right : Option (Grid 12) := box27686_27_gram1760_rightRows.map Grid.ofRows
private theorem box27686_27_gram1760_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1760_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1760_right := by decide +kernel

private def box27686_27_gram1761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1760_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a185a14051954150318621762184a0984061a581738073a6537653914363525371405184a043a721a787a3a27382735273a073807387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_27_gram1761_run0 : Option (Grid 12) := box27686_27_gram1761_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1761_run0_eq : (box27686_27_gram1760_left.bind (run row27686Orientation.signs 32 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a185a14051954150318621762184a0984061a581738073a6537653914363525371405184a043a721a787a3a27382735273a073807387a175a154a150a1a471a371)) = box27686_27_gram1761_run0 := by decide +kernel

private def box27686_27_gram1761_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1761_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a1))).map Grid.toRows)
private def box27686_27_gram1761_run32 : Option (Grid 12) := box27686_27_gram1761_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1761_run32_eq : (box27686_27_gram1761_run0.bind (run row27686Orientation.signs 22 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a1)) = box27686_27_gram1761_run32 := by decide +kernel

private theorem box27686_27_gram1761_run : box27686_27_gram1760_left.bind (run row27686Orientation.signs 54 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a185a14051954150318621762184a0984061a581738073a6537653914363525371405184a043a721a787a3a27382735273a073807387a175a154a150a1a471a371) = box27686_27_gram1761_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a185a14051954150318621762184a0984061a581738073a6537653914363525371405184a043a721a787a3a27382735273a073807387a175a154a150a1a471a371 box27686_27_gram1761_run0_eq (box27686_27_gram1761_run32_eq)

def box27686_27_gram1761 : Tree 12 := .close 54 0x70627681608186b996b898b696756175817387a1867176219840974096b886756175857381738073975387a185a14051954150318621762184a0984061a581738073a6537653914363525371405184a043a721a787a3a27382735273a073807387a175a154a150a1a471a371
private theorem box27686_27_gram1761_checked : box27686_27_gram1761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1760_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1761_run (by decide +kernel)

private def box27686_27_gram1762_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1760_right.bind (run row27686Orientation.signs 32 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a0984097402130861021a761a5a2738073a65376539143635252a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371))).map Grid.toRows)
private def box27686_27_gram1762_run0 : Option (Grid 12) := box27686_27_gram1762_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1762_run0_eq : (box27686_27_gram1760_right.bind (run row27686Orientation.signs 32 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a0984097402130861021a761a5a2738073a65376539143635252a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371)) = box27686_27_gram1762_run0 := by decide +kernel

private def box27686_27_gram1762_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1762_run0.bind (run row27686Orientation.signs 27 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a098409740))).map Grid.toRows)
private def box27686_27_gram1762_run32 : Option (Grid 12) := box27686_27_gram1762_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1762_run32_eq : (box27686_27_gram1762_run0.bind (run row27686Orientation.signs 27 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a098409740)) = box27686_27_gram1762_run32 := by decide +kernel

private theorem box27686_27_gram1762_run : box27686_27_gram1760_right.bind (run row27686Orientation.signs 59 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a0984097402130861021a761a5a2738073a65376539143635252a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371) = box27686_27_gram1762_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a0984097402130861021a761a5a2738073a65376539143635252a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371 box27686_27_gram1762_run0_eq (box27686_27_gram1762_run32_eq)

def box27686_27_gram1762 : Tree 12 := .close 59 0xa09898b6967586717621a94098409740213086b996b896758675617585738173975387a14051954185415031762184a032a0984097402130861021a761a5a2738073a65376539143635252a15371405184a032a0213043a732a721a787a3a27352738173a0738073507387a175a154a150a1a471a371
private theorem box27686_27_gram1762_checked : box27686_27_gram1762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1760_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1762_run (by decide +kernel)

def box27686_27_gram1760 : Tree 12 := .split 15 0x8173217387a1405150313270632032a787a3a0726072a371537170313270 1 10 (112947225877595) box27686_27_gram1761 box27686_27_gram1762
private theorem box27686_27_gram1760_checked : box27686_27_gram1760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1759_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1760_run box27686_27_gram1760_left_eq box27686_27_gram1760_right_eq box27686_27_gram1761_checked box27686_27_gram1762_checked

private def box27686_27_gram1763_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1759_right.bind (run row27686Orientation.signs 19 0x6372213021a7a27352738073765340513270632032a787a35073a0726072a371537170313270))).map Grid.toRows)
private def box27686_27_gram1763_run0 : Option (Grid 12) := box27686_27_gram1763_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1763_run0_eq : (box27686_27_gram1759_right.bind (run row27686Orientation.signs 19 0x6372213021a7a27352738073765340513270632032a787a35073a0726072a371537170313270)) = box27686_27_gram1763_run0 := by decide +kernel

private theorem box27686_27_gram1763_run : box27686_27_gram1759_right.bind (run row27686Orientation.signs 19 0x6372213021a7a27352738073765340513270632032a787a35073a0726072a371537170313270) = box27686_27_gram1763_run0 :=
  box27686_27_gram1763_run0_eq

private def box27686_27_gram1763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1763_run0 0 0 1 10 (112947225877595) false).map Grid.toRows)
private def box27686_27_gram1763_left : Option (Grid 12) := box27686_27_gram1763_leftRows.map Grid.ofRows
private theorem box27686_27_gram1763_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1763_run0 0 0 1 10 (112947225877595) false = box27686_27_gram1763_left := by decide +kernel

private def box27686_27_gram1763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1763_run0 0 0 1 10 (112947225877595) true).map Grid.toRows)
private def box27686_27_gram1763_right : Option (Grid 12) := box27686_27_gram1763_rightRows.map Grid.ofRows
private theorem box27686_27_gram1763_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1763_run0 0 0 1 10 (112947225877595) true = box27686_27_gram1763_right := by decide +kernel

private def box27686_27_gram1764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1763_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597538671954176219840617581738073914353714051762184a043a721a761a587a3a073a6537653635287a175a154a152a150a1a471a371a271))).map Grid.toRows)
private def box27686_27_gram1764_run0 : Option (Grid 12) := box27686_27_gram1764_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1764_run0_eq : (box27686_27_gram1763_left.bind (run row27686Orientation.signs 32 0x86b996b898b6967597538671954176219840617581738073914353714051762184a043a721a761a587a3a073a6537653635287a175a154a152a150a1a471a371a271)) = box27686_27_gram1764_run0 := by decide +kernel

private def box27686_27_gram1764_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1764_run0.bind (run row27686Orientation.signs 1 0x86b9))).map Grid.toRows)
private def box27686_27_gram1764_run32 : Option (Grid 12) := box27686_27_gram1764_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1764_run32_eq : (box27686_27_gram1764_run0.bind (run row27686Orientation.signs 1 0x86b9)) = box27686_27_gram1764_run32 := by decide +kernel

private theorem box27686_27_gram1764_run : box27686_27_gram1763_left.bind (run row27686Orientation.signs 33 0x86b996b898b6967597538671954176219840617581738073914353714051762184a043a721a761a587a3a073a6537653635287a175a154a152a150a1a471a371a271) = box27686_27_gram1764_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x86b996b898b6967597538671954176219840617581738073914353714051762184a043a721a761a587a3a073a6537653635287a175a154a152a150a1a471a371a271 box27686_27_gram1764_run0_eq (box27686_27_gram1764_run32_eq)

def box27686_27_gram1764 : Tree 12 := .close 33 0x86b996b898b6967597538671954176219840617581738073914353714051762184a043a721a761a587a3a073a6537653635287a175a154a152a150a1a471a371a271
private theorem box27686_27_gram1764_checked : box27686_27_gram1764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1763_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1764_run (by decide +kernel)

private def box27686_27_gram1765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1763_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675867561758573827397539541854176219840974021308610321021a761a581738073a6539143635287a152a15371a2715271405184a032a0213043a732a721a787a3a273a07375a154a150a1a471a371))).map Grid.toRows)
private def box27686_27_gram1765_run0 : Option (Grid 12) := box27686_27_gram1765_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1765_run0_eq : (box27686_27_gram1763_right.bind (run row27686Orientation.signs 32 0x862186b996b898b69675867561758573827397539541854176219840974021308610321021a761a581738073a6539143635287a152a15371a2715271405184a032a0213043a732a721a787a3a273a07375a154a150a1a471a371)) = box27686_27_gram1765_run0 := by decide +kernel

private def box27686_27_gram1765_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1765_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b6967586756175857382739753954185417621))).map Grid.toRows)
private def box27686_27_gram1765_run32 : Option (Grid 12) := box27686_27_gram1765_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1765_run32_eq : (box27686_27_gram1765_run0.bind (run row27686Orientation.signs 13 0x862186b996b898b6967586756175857382739753954185417621)) = box27686_27_gram1765_run32 := by decide +kernel

private theorem box27686_27_gram1765_run : box27686_27_gram1763_right.bind (run row27686Orientation.signs 45 0x862186b996b898b69675867561758573827397539541854176219840974021308610321021a761a581738073a6539143635287a152a15371a2715271405184a032a0213043a732a721a787a3a273a07375a154a150a1a471a371) = box27686_27_gram1765_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x862186b996b898b69675867561758573827397539541854176219840974021308610321021a761a581738073a6539143635287a152a15371a2715271405184a032a0213043a732a721a787a3a273a07375a154a150a1a471a371 box27686_27_gram1765_run0_eq (box27686_27_gram1765_run32_eq)

def box27686_27_gram1765 : Tree 12 := .close 45 0x862186b996b898b69675867561758573827397539541854176219840974021308610321021a761a581738073a6539143635287a152a15371a2715271405184a032a0213043a732a721a787a3a273a07375a154a150a1a471a371
private theorem box27686_27_gram1765_checked : box27686_27_gram1765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1763_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1765_run (by decide +kernel)

def box27686_27_gram1763 : Tree 12 := .split 19 0x6372213021a7a27352738073765340513270632032a787a35073a0726072a371537170313270 1 10 (112947225877595) box27686_27_gram1764 box27686_27_gram1765
private theorem box27686_27_gram1763_checked : box27686_27_gram1763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1759_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1763_run box27686_27_gram1763_left_eq box27686_27_gram1763_right_eq box27686_27_gram1764_checked box27686_27_gram1765_checked

def box27686_27_gram1759 : Tree 12 := .split 5 0x507375a1847154717031 3 7 (97080175932041) box27686_27_gram1760 box27686_27_gram1763
private theorem box27686_27_gram1759_checked : box27686_27_gram1759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1749_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1759_run box27686_27_gram1759_left_eq box27686_27_gram1759_right_eq box27686_27_gram1760_checked box27686_27_gram1763_checked

def box27686_27_gram1749 : Tree 12 := .split 1 0x54a1 1 7 (-39416545444152) box27686_27_gram1750 box27686_27_gram1759
theorem box27686_27_gram1749_checked : box27686_27_gram1749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1729_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1749_run box27686_27_gram1749_left_eq box27686_27_gram1749_right_eq box27686_27_gram1750_checked box27686_27_gram1759_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
