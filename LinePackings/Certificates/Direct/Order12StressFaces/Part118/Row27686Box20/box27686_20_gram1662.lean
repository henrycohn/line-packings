module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1642_right.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_20_gram1662_run0 : Option (Grid 12) := box27686_20_gram1662_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1662_run0_eq : (box27686_20_gram1642_right.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_20_gram1662_run0 := by decide +kernel

private theorem box27686_20_gram1662_run : box27686_20_gram1642_right.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_20_gram1662_run0 :=
  box27686_20_gram1662_run0_eq

private def box27686_20_gram1662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1662_run0 0 0 1 7 (-58767201607449) false).map Grid.toRows)
private def box27686_20_gram1662_left : Option (Grid 12) := box27686_20_gram1662_leftRows.map Grid.ofRows
private theorem box27686_20_gram1662_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1662_run0 0 0 1 7 (-58767201607449) false = box27686_20_gram1662_left := by decide +kernel

private def box27686_20_gram1662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1662_run0 0 0 1 7 (-58767201607449) true).map Grid.toRows)
private def box27686_20_gram1662_right : Option (Grid 12) := box27686_20_gram1662_rightRows.map Grid.ofRows
private theorem box27686_20_gram1662_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1662_run0 0 0 1 7 (-58767201607449) true = box27686_20_gram1662_right := by decide +kernel

private def box27686_20_gram1663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1662_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a0213043a7a0738073975361525271a45143515431503140313270213087a35471537170519541327084a743a7a37575a1a4715471a371537143713271705175317031))).map Grid.toRows)
private def box27686_20_gram1663_run0 : Option (Grid 12) := box27686_20_gram1663_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1663_run0_eq : (box27686_20_gram1662_left.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a0213043a7a0738073975361525271a45143515431503140313270213087a35471537170519541327084a743a7a37575a1a4715471a371537143713271705175317031)) = box27686_20_gram1663_run0 := by decide +kernel

private def box27686_20_gram1663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1663_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a02130))).map Grid.toRows)
private def box27686_20_gram1663_run32 : Option (Grid 12) := box27686_20_gram1663_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1663_run32_eq : (box27686_20_gram1663_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a02130)) = box27686_20_gram1663_run32 := by decide +kernel

private def box27686_20_gram1663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1663_run32.bind (run row27686Orientation.signs 5 0x98b696758621762182a0))).map Grid.toRows)
private def box27686_20_gram1663_run64 : Option (Grid 12) := box27686_20_gram1663_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1663_run64_eq : (box27686_20_gram1663_run32.bind (run row27686Orientation.signs 5 0x98b696758621762182a0)) = box27686_20_gram1663_run64 := by decide +kernel

private theorem box27686_20_gram1663_run : box27686_20_gram1662_left.bind (run row27686Orientation.signs 69 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a0213043a7a0738073975361525271a45143515431503140313270213087a35471537170519541327084a743a7a37575a1a4715471a371537143713271705175317031) = box27686_20_gram1663_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a0213043a7a0738073975361525271a45143515431503140313270213087a35471537170519541327084a743a7a37575a1a4715471a371537143713271705175317031 box27686_20_gram1663_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a02130 box27686_20_gram1663_run32_eq (box27686_20_gram1663_run64_eq))

def box27686_20_gram1663 : Tree 12 := .close 69 0x98b696758621762182a0984086b99675617580439571762184a0984061a584937653914380434031a62184a0984097409540632043a780436152a2715271a45154314031602184a0213043a7a0738073975361525271a45143515431503140313270213087a35471537170519541327084a743a7a37575a1a4715471a371537143713271705175317031
private theorem box27686_20_gram1663_checked : box27686_20_gram1663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1662_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1663_run (by decide +kernel)

private def box27686_20_gram1664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1662_right.bind (run row27686Orientation.signs 9 0x9541327084a732a7a4715471a37187317031))).map Grid.toRows)
private def box27686_20_gram1664_run0 : Option (Grid 12) := box27686_20_gram1664_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1664_run0_eq : (box27686_20_gram1662_right.bind (run row27686Orientation.signs 9 0x9541327084a732a7a4715471a37187317031)) = box27686_20_gram1664_run0 := by decide +kernel

private theorem box27686_20_gram1664_run : box27686_20_gram1662_right.bind (run row27686Orientation.signs 9 0x9541327084a732a7a4715471a37187317031) = box27686_20_gram1664_run0 :=
  box27686_20_gram1664_run0_eq

private def box27686_20_gram1664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1664_run0 0 0 1 10 (127490167093844) false).map Grid.toRows)
private def box27686_20_gram1664_left : Option (Grid 12) := box27686_20_gram1664_leftRows.map Grid.ofRows
private theorem box27686_20_gram1664_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1664_run0 0 0 1 10 (127490167093844) false = box27686_20_gram1664_left := by decide +kernel

private def box27686_20_gram1664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1664_run0 0 0 1 10 (127490167093844) true).map Grid.toRows)
private def box27686_20_gram1664_right : Option (Grid 12) := box27686_20_gram1664_rightRows.map Grid.ofRows
private theorem box27686_20_gram1664_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1664_run0 0 0 1 10 (127490167093844) true = box27686_20_gram1664_right := by decide +kernel

private def box27686_20_gram1665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1664_left.bind (run row27686Orientation.signs 16 0x84a0503132708073607287a1547153717051403143a787a375a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram1665_run0 : Option (Grid 12) := box27686_20_gram1665_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1665_run0_eq : (box27686_20_gram1664_left.bind (run row27686Orientation.signs 16 0x84a0503132708073607287a1547153717051403143a787a375a1a471a371a051)) = box27686_20_gram1665_run0 := by decide +kernel

private theorem box27686_20_gram1665_run : box27686_20_gram1664_left.bind (run row27686Orientation.signs 16 0x84a0503132708073607287a1547153717051403143a787a375a1a471a371a051) = box27686_20_gram1665_run0 :=
  box27686_20_gram1665_run0_eq

private def box27686_20_gram1665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1665_run0 0 0 3 7 (106687073177002) false).map Grid.toRows)
private def box27686_20_gram1665_left : Option (Grid 12) := box27686_20_gram1665_leftRows.map Grid.ofRows
private theorem box27686_20_gram1665_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1665_run0 0 0 3 7 (106687073177002) false = box27686_20_gram1665_left := by decide +kernel

private def box27686_20_gram1665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1665_run0 0 0 3 7 (106687073177002) true).map Grid.toRows)
private def box27686_20_gram1665_right : Option (Grid 12) := box27686_20_gram1665_rightRows.map Grid.ofRows
private theorem box27686_20_gram1665_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1665_run0 0 0 3 7 (106687073177002) true = box27686_20_gram1665_right := by decide +kernel

private def box27686_20_gram1666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978398438621762184a082a061a58273807376a287a195719741a6212130819395439143615252a1a271543140313270213043a732a75273a073a3715371703132709840))).map Grid.toRows)
private def box27686_20_gram1666_run0 : Option (Grid 12) := box27686_20_gram1666_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1666_run0_eq : (box27686_20_gram1665_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978398438621762184a082a061a58273807376a287a195719741a6212130819395439143615252a1a271543140313270213043a732a75273a073a3715371703132709840)) = box27686_20_gram1666_run0 := by decide +kernel

private def box27686_20_gram1666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1666_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597839843))).map Grid.toRows)
private def box27686_20_gram1666_run32 : Option (Grid 12) := box27686_20_gram1666_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1666_run32_eq : (box27686_20_gram1666_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967597839843)) = box27686_20_gram1666_run32 := by decide +kernel

private theorem box27686_20_gram1666_run : box27686_20_gram1665_left.bind (run row27686Orientation.signs 38 0x86b996b898b69675978398438621762184a082a061a58273807376a287a195719741a6212130819395439143615252a1a271543140313270213043a732a75273a073a3715371703132709840) = box27686_20_gram1666_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b69675978398438621762184a082a061a58273807376a287a195719741a6212130819395439143615252a1a271543140313270213043a732a75273a073a3715371703132709840 box27686_20_gram1666_run0_eq (box27686_20_gram1666_run32_eq)

def box27686_20_gram1666 : Tree 12 := .close 38 0x86b996b898b69675978398438621762184a082a061a58273807376a287a195719741a6212130819395439143615252a1a271543140313270213043a732a75273a073a3715371703132709840
private theorem box27686_20_gram1666_checked : box27686_20_gram1666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1665_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1666_run (by decide +kernel)

private def box27686_20_gram1667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1665_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a0213061a581939753a65395439143804376a2635252a1a271543184a0327098402130632043a732a760755273a0738073a3715371327175317031))).map Grid.toRows)
private def box27686_20_gram1667_run0 : Option (Grid 12) := box27686_20_gram1667_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1667_run0_eq : (box27686_20_gram1665_right.bind (run row27686Orientation.signs 32 0x86b996b898b6967598438621762184a082a0213061a581939753a65395439143804376a2635252a1a271543184a0327098402130632043a732a760755273a0738073a3715371327175317031)) = box27686_20_gram1667_run0 := by decide +kernel

private def box27686_20_gram1667_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1667_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967598438621))).map Grid.toRows)
private def box27686_20_gram1667_run32 : Option (Grid 12) := box27686_20_gram1667_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1667_run32_eq : (box27686_20_gram1667_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967598438621)) = box27686_20_gram1667_run32 := by decide +kernel

private theorem box27686_20_gram1667_run : box27686_20_gram1665_right.bind (run row27686Orientation.signs 38 0x86b996b898b6967598438621762184a082a0213061a581939753a65395439143804376a2635252a1a271543184a0327098402130632043a732a760755273a0738073a3715371327175317031) = box27686_20_gram1667_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b6967598438621762184a082a0213061a581939753a65395439143804376a2635252a1a271543184a0327098402130632043a732a760755273a0738073a3715371327175317031 box27686_20_gram1667_run0_eq (box27686_20_gram1667_run32_eq)

def box27686_20_gram1667 : Tree 12 := .close 38 0x86b996b898b6967598438621762184a082a0213061a581939753a65395439143804376a2635252a1a271543184a0327098402130632043a732a760755273a0738073a3715371327175317031
private theorem box27686_20_gram1667_checked : box27686_20_gram1667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1665_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1667_run (by decide +kernel)

def box27686_20_gram1665 : Tree 12 := .split 16 0x84a0503132708073607287a1547153717051403143a787a375a1a471a371a051 3 7 (106687073177002) box27686_20_gram1666 box27686_20_gram1667
private theorem box27686_20_gram1665_checked : box27686_20_gram1665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1664_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1665_run box27686_20_gram1665_left_eq box27686_20_gram1665_right_eq box27686_20_gram1666_checked box27686_20_gram1667_checked

private def box27686_20_gram1668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1664_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a584938073975376a270a2a0515031a62198a084a03270a940807391436372615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_20_gram1668_run0 : Option (Grid 12) := box27686_20_gram1668_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1668_run0_eq : (box27686_20_gram1664_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a584938073975376a270a2a0515031a62198a084a03270a940807391436372615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051)) = box27686_20_gram1668_run0 := by decide +kernel

private def box27686_20_gram1668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1668_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a5))).map Grid.toRows)
private def box27686_20_gram1668_run32 : Option (Grid 12) := box27686_20_gram1668_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1668_run32_eq : (box27686_20_gram1668_run0.bind (run row27686Orientation.signs 22 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a5)) = box27686_20_gram1668_run32 := by decide +kernel

private theorem box27686_20_gram1668_run : box27686_20_gram1664_right.bind (run row27686Orientation.signs 54 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a584938073975376a270a2a0515031a62198a084a03270a940807391436372615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051) = box27686_20_gram1668_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a584938073975376a270a2a0515031a62198a084a03270a940807391436372615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051 box27686_20_gram1668_run0_eq (box27686_20_gram1668_run32_eq)

def box27686_20_gram1668 : Tree 12 := .close 54 0x63b996b8b39898b6967563758621762182a0984086b99675617597539571a271762184a098409540213061a584938073975376a270a2a0515031a62198a084a03270a940807391436372615252a154715371a271527170514031213043a732a787a3a07375a1a471a371a051
private theorem box27686_20_gram1668_checked : box27686_20_gram1668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1664_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1668_run (by decide +kernel)

def box27686_20_gram1664 : Tree 12 := .split 9 0x9541327084a732a7a4715471a37187317031 1 10 (127490167093844) box27686_20_gram1665 box27686_20_gram1668
private theorem box27686_20_gram1664_checked : box27686_20_gram1664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1662_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1664_run box27686_20_gram1664_left_eq box27686_20_gram1664_right_eq box27686_20_gram1665_checked box27686_20_gram1668_checked

def box27686_20_gram1662 : Tree 12 := .split 2 0xa273a371 1 7 (-58767201607449) box27686_20_gram1663 box27686_20_gram1664
theorem box27686_20_gram1662_checked : box27686_20_gram1662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1642_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1662_run box27686_20_gram1662_left_eq box27686_20_gram1662_right_eq box27686_20_gram1663_checked box27686_20_gram1664_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
