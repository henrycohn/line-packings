module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1552_right.bind (run row27686Orientation.signs 4 0x3210213032a7a351))).map Grid.toRows)
private def box27686_18_gram1622_run0 : Option (Grid 12) := box27686_18_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1622_run0_eq : (box27686_18_gram1552_right.bind (run row27686Orientation.signs 4 0x3210213032a7a351)) = box27686_18_gram1622_run0 := by decide +kernel

private theorem box27686_18_gram1622_run : box27686_18_gram1552_right.bind (run row27686Orientation.signs 4 0x3210213032a7a351) = box27686_18_gram1622_run0 :=
  box27686_18_gram1622_run0_eq

private def box27686_18_gram1622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1622_run0 0 0 1 7 (-84195947443695) false).map Grid.toRows)
private def box27686_18_gram1622_left : Option (Grid 12) := box27686_18_gram1622_leftRows.map Grid.ofRows
private theorem box27686_18_gram1622_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1622_run0 0 0 1 7 (-84195947443695) false = box27686_18_gram1622_left := by decide +kernel

private def box27686_18_gram1622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1622_run0 0 0 1 7 (-84195947443695) true).map Grid.toRows)
private def box27686_18_gram1622_right : Option (Grid 12) := box27686_18_gram1622_rightRows.map Grid.ofRows
private theorem box27686_18_gram1622_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1622_run0 0 0 1 7 (-84195947443695) true = box27686_18_gram1622_right := by decide +kernel

private def box27686_18_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1622_left.bind (run row27686Orientation.signs 3 0x71a571327531))).map Grid.toRows)
private def box27686_18_gram1623_run0 : Option (Grid 12) := box27686_18_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1623_run0_eq : (box27686_18_gram1622_left.bind (run row27686Orientation.signs 3 0x71a571327531)) = box27686_18_gram1623_run0 := by decide +kernel

private theorem box27686_18_gram1623_run : box27686_18_gram1622_left.bind (run row27686Orientation.signs 3 0x71a571327531) = box27686_18_gram1623_run0 :=
  box27686_18_gram1623_run0_eq

def box27686_18_gram1623 : Tree 12 := .close 3 0x71a571327531
private theorem box27686_18_gram1623_checked : box27686_18_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1622_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1623_run (by decide +kernel)

private theorem box27686_18_gram1624_run : box27686_18_gram1622_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1622_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1622_right

private def box27686_18_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1622_right 0 0 3 7 (159662089699155) false).map Grid.toRows)
private def box27686_18_gram1624_left : Option (Grid 12) := box27686_18_gram1624_leftRows.map Grid.ofRows
private theorem box27686_18_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1622_right 0 0 3 7 (159662089699155) false = box27686_18_gram1624_left := by decide +kernel

private def box27686_18_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1622_right 0 0 3 7 (159662089699155) true).map Grid.toRows)
private def box27686_18_gram1624_right : Option (Grid 12) := box27686_18_gram1624_rightRows.map Grid.ofRows
private theorem box27686_18_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1622_right 0 0 3 7 (159662089699155) true = box27686_18_gram1624_right := by decide +kernel

private theorem box27686_18_gram1625_run : box27686_18_gram1624_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1624_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1624_left

private def box27686_18_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1624_left 0 0 1 10 (161302494906259) false).map Grid.toRows)
private def box27686_18_gram1625_left : Option (Grid 12) := box27686_18_gram1625_leftRows.map Grid.ofRows
private theorem box27686_18_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1624_left 0 0 1 10 (161302494906259) false = box27686_18_gram1625_left := by decide +kernel

private def box27686_18_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1624_left 0 0 1 10 (161302494906259) true).map Grid.toRows)
private def box27686_18_gram1625_right : Option (Grid 12) := box27686_18_gram1625_rightRows.map Grid.ofRows
private theorem box27686_18_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1624_left 0 0 1 10 (161302494906259) true = box27686_18_gram1625_right := by decide +kernel

private theorem box27686_18_gram1626_run : box27686_18_gram1625_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1625_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1625_left

private def box27686_18_gram1626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1625_left 0 0 1 7 (-53756677152805) false).map Grid.toRows)
private def box27686_18_gram1626_left : Option (Grid 12) := box27686_18_gram1626_leftRows.map Grid.ofRows
private theorem box27686_18_gram1626_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1625_left 0 0 1 7 (-53756677152805) false = box27686_18_gram1626_left := by decide +kernel

private def box27686_18_gram1626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1625_left 0 0 1 7 (-53756677152805) true).map Grid.toRows)
private def box27686_18_gram1626_right : Option (Grid 12) := box27686_18_gram1626_rightRows.map Grid.ofRows
private theorem box27686_18_gram1626_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1625_left 0 0 1 7 (-53756677152805) true = box27686_18_gram1626_right := by decide +kernel

private def box27686_18_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1626_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531))).map Grid.toRows)
private def box27686_18_gram1627_run0 : Option (Grid 12) := box27686_18_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1627_run0_eq : (box27686_18_gram1626_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531)) = box27686_18_gram1627_run0 := by decide +kernel

private theorem box27686_18_gram1627_run : box27686_18_gram1626_left.bind (run row27686Orientation.signs 5 0xa17575a1753171a57531) = box27686_18_gram1627_run0 :=
  box27686_18_gram1627_run0_eq

def box27686_18_gram1627 : Tree 12 := .close 5 0xa17575a1753171a57531
private theorem box27686_18_gram1627_checked : box27686_18_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1626_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1627_run (by decide +kernel)

private theorem box27686_18_gram1628_run : box27686_18_gram1626_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1626_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1626_right

private def box27686_18_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1626_right 0 0 3 7 (135844372421546) false).map Grid.toRows)
private def box27686_18_gram1628_left : Option (Grid 12) := box27686_18_gram1628_leftRows.map Grid.ofRows
private theorem box27686_18_gram1628_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1626_right 0 0 3 7 (135844372421546) false = box27686_18_gram1628_left := by decide +kernel

private def box27686_18_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1626_right 0 0 3 7 (135844372421546) true).map Grid.toRows)
private def box27686_18_gram1628_right : Option (Grid 12) := box27686_18_gram1628_rightRows.map Grid.ofRows
private theorem box27686_18_gram1628_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1626_right 0 0 3 7 (135844372421546) true = box27686_18_gram1628_right := by decide +kernel

private def box27686_18_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1628_left.bind (run row27686Orientation.signs 7 0xa273321021303210213032a7a371))).map Grid.toRows)
private def box27686_18_gram1629_run0 : Option (Grid 12) := box27686_18_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1629_run0_eq : (box27686_18_gram1628_left.bind (run row27686Orientation.signs 7 0xa273321021303210213032a7a371)) = box27686_18_gram1629_run0 := by decide +kernel

private theorem box27686_18_gram1629_run : box27686_18_gram1628_left.bind (run row27686Orientation.signs 7 0xa273321021303210213032a7a371) = box27686_18_gram1629_run0 :=
  box27686_18_gram1629_run0_eq

private def box27686_18_gram1629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1629_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram1629_left : Option (Grid 12) := box27686_18_gram1629_leftRows.map Grid.ofRows
private theorem box27686_18_gram1629_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1629_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1629_left := by decide +kernel

private def box27686_18_gram1629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1629_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram1629_right : Option (Grid 12) := box27686_18_gram1629_rightRows.map Grid.ofRows
private theorem box27686_18_gram1629_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1629_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1629_right := by decide +kernel

private theorem box27686_18_gram1630_run : box27686_18_gram1629_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram1629_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram1629_left

private def box27686_18_gram1630_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1629_left 0 0 1 7 (-38537042007360) false).map Grid.toRows)
private def box27686_18_gram1630_left : Option (Grid 12) := box27686_18_gram1630_leftRows.map Grid.ofRows
private theorem box27686_18_gram1630_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1629_left 0 0 1 7 (-38537042007360) false = box27686_18_gram1630_left := by decide +kernel

private def box27686_18_gram1630_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1629_left 0 0 1 7 (-38537042007360) true).map Grid.toRows)
private def box27686_18_gram1630_right : Option (Grid 12) := box27686_18_gram1630_rightRows.map Grid.ofRows
private theorem box27686_18_gram1630_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1629_left 0 0 1 7 (-38537042007360) true = box27686_18_gram1630_right := by decide +kernel

private def box27686_18_gram1631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1630_left.bind (run row27686Orientation.signs 13 0x3210a0514051503121305471537132a7504375a1a471a3714371))).map Grid.toRows)
private def box27686_18_gram1631_run0 : Option (Grid 12) := box27686_18_gram1631_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1631_run0_eq : (box27686_18_gram1630_left.bind (run row27686Orientation.signs 13 0x3210a0514051503121305471537132a7504375a1a471a3714371)) = box27686_18_gram1631_run0 := by decide +kernel

private theorem box27686_18_gram1631_run : box27686_18_gram1630_left.bind (run row27686Orientation.signs 13 0x3210a0514051503121305471537132a7504375a1a471a3714371) = box27686_18_gram1631_run0 :=
  box27686_18_gram1631_run0_eq

private def box27686_18_gram1631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1631_run0 0 0 3 7 (123935513782741) false).map Grid.toRows)
private def box27686_18_gram1631_left : Option (Grid 12) := box27686_18_gram1631_leftRows.map Grid.ofRows
private theorem box27686_18_gram1631_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1631_run0 0 0 3 7 (123935513782741) false = box27686_18_gram1631_left := by decide +kernel

private def box27686_18_gram1631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1631_run0 0 0 3 7 (123935513782741) true).map Grid.toRows)
private def box27686_18_gram1631_right : Option (Grid 12) := box27686_18_gram1631_rightRows.map Grid.ofRows
private theorem box27686_18_gram1631_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1631_run0 0 0 3 7 (123935513782741) true = box27686_18_gram1631_right := by decide +kernel

private def box27686_18_gram1632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1631_left.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a3717031))).map Grid.toRows)
private def box27686_18_gram1632_run0 : Option (Grid 12) := box27686_18_gram1632_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1632_run0_eq : (box27686_18_gram1631_left.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a3717031)) = box27686_18_gram1632_run0 := by decide +kernel

private theorem box27686_18_gram1632_run : box27686_18_gram1631_left.bind (run row27686Orientation.signs 8 0x2130321021303210213032a7a3717031) = box27686_18_gram1632_run0 :=
  box27686_18_gram1632_run0_eq

private def box27686_18_gram1632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1632_run0 0 0 1 10 (126806222895172) false).map Grid.toRows)
private def box27686_18_gram1632_left : Option (Grid 12) := box27686_18_gram1632_leftRows.map Grid.ofRows
private theorem box27686_18_gram1632_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1632_run0 0 0 1 10 (126806222895172) false = box27686_18_gram1632_left := by decide +kernel

private def box27686_18_gram1632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1632_run0 0 0 1 10 (126806222895172) true).map Grid.toRows)
private def box27686_18_gram1632_right : Option (Grid 12) := box27686_18_gram1632_rightRows.map Grid.ofRows
private theorem box27686_18_gram1632_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1632_run0 0 0 1 10 (126806222895172) true = box27686_18_gram1632_right := by decide +kernel

private def box27686_18_gram1633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1632_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a061a58493975376a24351a051405195415031a62198a0a94021308073914361525471537152715431403132a043a787a3a07375a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_18_gram1633_run0 : Option (Grid 12) := box27686_18_gram1633_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1633_run0_eq : (box27686_18_gram1632_left.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a061a58493975376a24351a051405195415031a62198a0a94021308073914361525471537152715431403132a043a787a3a07375a152a1a471a371a271a051)) = box27686_18_gram1633_run0 := by decide +kernel

private def box27686_18_gram1633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1633_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696718621762182a0984086b99675617580439571a2717621))).map Grid.toRows)
private def box27686_18_gram1633_run32 : Option (Grid 12) := box27686_18_gram1633_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1633_run32_eq : (box27686_18_gram1633_run0.bind (run row27686Orientation.signs 15 0x86b996b898b696718621762182a0984086b99675617580439571a2717621)) = box27686_18_gram1633_run32 := by decide +kernel

private theorem box27686_18_gram1633_run : box27686_18_gram1632_left.bind (run row27686Orientation.signs 47 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a061a58493975376a24351a051405195415031a62198a0a94021308073914361525471537152715431403132a043a787a3a07375a152a1a471a371a271a051) = box27686_18_gram1633_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a061a58493975376a24351a051405195415031a62198a0a94021308073914361525471537152715431403132a043a787a3a07375a152a1a471a371a271a051 box27686_18_gram1633_run0_eq (box27686_18_gram1633_run32_eq)

def box27686_18_gram1633 : Tree 12 := .close 47 0x86b996b898b696718621762182a0984086b99675617580439571a271762184a061a58493975376a24351a051405195415031a62198a0a94021308073914361525471537152715431403132a043a787a3a07375a152a1a471a371a271a051
private theorem box27686_18_gram1633_checked : box27686_18_gram1633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1632_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1633_run (by decide +kernel)

private def box27686_18_gram1634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1632_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_18_gram1634_run0 : Option (Grid 12) := box27686_18_gram1634_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1634_run0_eq : (box27686_18_gram1632_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271)) = box27686_18_gram1634_run0 := by decide +kernel

private theorem box27686_18_gram1634_run : box27686_18_gram1632_right.bind (run row27686Orientation.signs 9 0x321021a7a2712130321032a721a7a371a271) = box27686_18_gram1634_run0 :=
  box27686_18_gram1634_run0_eq

def box27686_18_gram1634 : Tree 12 := .close 9 0x321021a7a2712130321032a721a7a371a271
private theorem box27686_18_gram1634_checked : box27686_18_gram1634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1632_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1634_run (by decide +kernel)

def box27686_18_gram1632 : Tree 12 := .split 8 0x2130321021303210213032a7a3717031 1 10 (126806222895172) box27686_18_gram1633 box27686_18_gram1634
private theorem box27686_18_gram1632_checked : box27686_18_gram1632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1631_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1632_run box27686_18_gram1632_left_eq box27686_18_gram1632_right_eq box27686_18_gram1633_checked box27686_18_gram1634_checked

private def box27686_18_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1631_right.bind (run row27686Orientation.signs 32 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a05195415431762198402130321043a7a375a17587a3615275a19571a4715271405154315231503184a0213084a743a732a7a375a175a073807391439043a37153714371873175317031))).map Grid.toRows)
private def box27686_18_gram1635_run0 : Option (Grid 12) := box27686_18_gram1635_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1635_run0_eq : (box27686_18_gram1631_right.bind (run row27686Orientation.signs 32 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a05195415431762198402130321043a7a375a17587a3615275a19571a4715271405154315231503184a0213084a743a732a7a375a175a073807391439043a37153714371873175317031)) = box27686_18_gram1635_run0 := by decide +kernel

private def box27686_18_gram1635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1635_run0.bind (run row27686Orientation.signs 32 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a0519541543176219840))).map Grid.toRows)
private def box27686_18_gram1635_run32 : Option (Grid 12) := box27686_18_gram1635_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1635_run32_eq : (box27686_18_gram1635_run0.bind (run row27686Orientation.signs 32 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a0519541543176219840)) = box27686_18_gram1635_run32 := by decide +kernel

private def box27686_18_gram1635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1635_run32.bind (run row27686Orientation.signs 2 0x98b698a3))).map Grid.toRows)
private def box27686_18_gram1635_run64 : Option (Grid 12) := box27686_18_gram1635_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1635_run64_eq : (box27686_18_gram1635_run32.bind (run row27686Orientation.signs 2 0x98b698a3)) = box27686_18_gram1635_run64 := by decide +kernel

private theorem box27686_18_gram1635_run : box27686_18_gram1631_right.bind (run row27686Orientation.signs 66 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a05195415431762198402130321043a7a375a17587a3615275a19571a4715271405154315231503184a0213084a743a732a7a375a175a073807391439043a37153714371873175317031) = box27686_18_gram1635_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a05195415431762198402130321043a7a375a17587a3615275a19571a4715271405154315231503184a0213084a743a732a7a375a175a073807391439043a37153714371873175317031 box27686_18_gram1635_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a0519541543176219840 box27686_18_gram1635_run32_eq (box27686_18_gram1635_run64_eq))

def box27686_18_gram1635 : Tree 12 := .close 66 0x98b698a3a983a382a3729671a27182618621762198a082a0a9402130321086b996756175a9838273a073807397539043a37275a1a4715371a271a05195415431762198402130321043a7a375a17587a3615275a19571a4715271405154315231503184a0213084a743a732a7a375a175a073807391439043a37153714371873175317031
private theorem box27686_18_gram1635_checked : box27686_18_gram1635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1631_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1635_run (by decide +kernel)

def box27686_18_gram1631 : Tree 12 := .split 13 0x3210a0514051503121305471537132a7504375a1a471a3714371 3 7 (123935513782741) box27686_18_gram1632 box27686_18_gram1635
private theorem box27686_18_gram1631_checked : box27686_18_gram1631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1630_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1631_run box27686_18_gram1631_left_eq box27686_18_gram1631_right_eq box27686_18_gram1632_checked box27686_18_gram1635_checked

private def box27686_18_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1630_right.bind (run row27686Orientation.signs 16 0xa372a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371))).map Grid.toRows)
private def box27686_18_gram1636_run0 : Option (Grid 12) := box27686_18_gram1636_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1636_run0_eq : (box27686_18_gram1630_right.bind (run row27686Orientation.signs 16 0xa372a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371)) = box27686_18_gram1636_run0 := by decide +kernel

private theorem box27686_18_gram1636_run : box27686_18_gram1630_right.bind (run row27686Orientation.signs 16 0xa372a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371) = box27686_18_gram1636_run0 :=
  box27686_18_gram1636_run0_eq

def box27686_18_gram1636 : Tree 12 := .close 16 0xa372a271a3212130321032a721a7a271a3212130321021a7a271213032a7a371
private theorem box27686_18_gram1636_checked : box27686_18_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1630_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1636_run (by decide +kernel)

def box27686_18_gram1630 : Tree 12 := .split 0 0x0 1 7 (-38537042007360) box27686_18_gram1631 box27686_18_gram1636
private theorem box27686_18_gram1630_checked : box27686_18_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1629_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1630_run box27686_18_gram1630_left_eq box27686_18_gram1630_right_eq box27686_18_gram1631_checked box27686_18_gram1636_checked

private def box27686_18_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1629_right.bind (run row27686Orientation.signs 22 0x32a7a321213032a7a321a271213032102130321032a7a351534143a7a372a27121303210213032a754a1a351))).map Grid.toRows)
private def box27686_18_gram1637_run0 : Option (Grid 12) := box27686_18_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1637_run0_eq : (box27686_18_gram1629_right.bind (run row27686Orientation.signs 22 0x32a7a321213032a7a321a271213032102130321032a7a351534143a7a372a27121303210213032a754a1a351)) = box27686_18_gram1637_run0 := by decide +kernel

private theorem box27686_18_gram1637_run : box27686_18_gram1629_right.bind (run row27686Orientation.signs 22 0x32a7a321213032a7a321a271213032102130321032a7a351534143a7a372a27121303210213032a754a1a351) = box27686_18_gram1637_run0 :=
  box27686_18_gram1637_run0_eq

private def box27686_18_gram1637_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1637_run0 0 0 1 7 (-38537042007360) false).map Grid.toRows)
private def box27686_18_gram1637_left : Option (Grid 12) := box27686_18_gram1637_leftRows.map Grid.ofRows
private theorem box27686_18_gram1637_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1637_run0 0 0 1 7 (-38537042007360) false = box27686_18_gram1637_left := by decide +kernel

private def box27686_18_gram1637_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1637_run0 0 0 1 7 (-38537042007360) true).map Grid.toRows)
private def box27686_18_gram1637_right : Option (Grid 12) := box27686_18_gram1637_rightRows.map Grid.ofRows
private theorem box27686_18_gram1637_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1637_run0 0 0 1 7 (-38537042007360) true = box27686_18_gram1637_right := by decide +kernel

private def box27686_18_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1637_left.bind (run row27686Orientation.signs 4 0x321021a7a2712130))).map Grid.toRows)
private def box27686_18_gram1638_run0 : Option (Grid 12) := box27686_18_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1638_run0_eq : (box27686_18_gram1637_left.bind (run row27686Orientation.signs 4 0x321021a7a2712130)) = box27686_18_gram1638_run0 := by decide +kernel

private theorem box27686_18_gram1638_run : box27686_18_gram1637_left.bind (run row27686Orientation.signs 4 0x321021a7a2712130) = box27686_18_gram1638_run0 :=
  box27686_18_gram1638_run0_eq

def box27686_18_gram1638 : Tree 12 := .close 4 0x321021a7a2712130
private theorem box27686_18_gram1638_checked : box27686_18_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1637_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1638_run (by decide +kernel)

private def box27686_18_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1637_right.bind (run row27686Orientation.signs 4 0x21a7a27121303210))).map Grid.toRows)
private def box27686_18_gram1639_run0 : Option (Grid 12) := box27686_18_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1639_run0_eq : (box27686_18_gram1637_right.bind (run row27686Orientation.signs 4 0x21a7a27121303210)) = box27686_18_gram1639_run0 := by decide +kernel

private theorem box27686_18_gram1639_run : box27686_18_gram1637_right.bind (run row27686Orientation.signs 4 0x21a7a27121303210) = box27686_18_gram1639_run0 :=
  box27686_18_gram1639_run0_eq

def box27686_18_gram1639 : Tree 12 := .close 4 0x21a7a27121303210
private theorem box27686_18_gram1639_checked : box27686_18_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1637_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1639_run (by decide +kernel)

def box27686_18_gram1637 : Tree 12 := .split 22 0x32a7a321213032a7a321a271213032102130321032a7a351534143a7a372a27121303210213032a754a1a351 1 7 (-38537042007360) box27686_18_gram1638 box27686_18_gram1639
private theorem box27686_18_gram1637_checked : box27686_18_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1629_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1637_run box27686_18_gram1637_left_eq box27686_18_gram1637_right_eq box27686_18_gram1638_checked box27686_18_gram1639_checked

def box27686_18_gram1629 : Tree 12 := .split 7 0xa273321021303210213032a7a371 1 10 (138304980232201) box27686_18_gram1630 box27686_18_gram1637
private theorem box27686_18_gram1629_checked : box27686_18_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1628_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1629_run box27686_18_gram1629_left_eq box27686_18_gram1629_right_eq box27686_18_gram1630_checked box27686_18_gram1637_checked

private def box27686_18_gram1640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1628_right.bind (run row27686Orientation.signs 28 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271))).map Grid.toRows)
private def box27686_18_gram1640_run0 : Option (Grid 12) := box27686_18_gram1640_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1640_run0_eq : (box27686_18_gram1628_right.bind (run row27686Orientation.signs 28 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271)) = box27686_18_gram1640_run0 := by decide +kernel

private theorem box27686_18_gram1640_run : box27686_18_gram1628_right.bind (run row27686Orientation.signs 28 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271) = box27686_18_gram1640_run0 :=
  box27686_18_gram1640_run0_eq

def box27686_18_gram1640 : Tree 12 := .close 28 0xa372a271a25152312130321032a7a3212130321032a7a271a3212130321032a7a271a32121303210a2712130321032a7a2732173a3713271
private theorem box27686_18_gram1640_checked : box27686_18_gram1640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1628_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1640_run (by decide +kernel)

def box27686_18_gram1628 : Tree 12 := .split 0 0x0 3 7 (135844372421546) box27686_18_gram1629 box27686_18_gram1640
private theorem box27686_18_gram1628_checked : box27686_18_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1626_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1628_run box27686_18_gram1628_left_eq box27686_18_gram1628_right_eq box27686_18_gram1629_checked box27686_18_gram1640_checked

def box27686_18_gram1626 : Tree 12 := .split 0 0x0 1 7 (-53756677152805) box27686_18_gram1627 box27686_18_gram1628
private theorem box27686_18_gram1626_checked : box27686_18_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1625_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1626_run box27686_18_gram1626_left_eq box27686_18_gram1626_right_eq box27686_18_gram1627_checked box27686_18_gram1628_checked

private def box27686_18_gram1641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1625_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_18_gram1641_run0 : Option (Grid 12) := box27686_18_gram1641_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1641_run0_eq : (box27686_18_gram1625_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_18_gram1641_run0 := by decide +kernel

private theorem box27686_18_gram1641_run : box27686_18_gram1625_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_18_gram1641_run0 :=
  box27686_18_gram1641_run0_eq

def box27686_18_gram1641 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_18_gram1641_checked : box27686_18_gram1641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1625_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1641_run (by decide +kernel)

def box27686_18_gram1625 : Tree 12 := .split 0 0x0 1 10 (161302494906259) box27686_18_gram1626 box27686_18_gram1641
private theorem box27686_18_gram1625_checked : box27686_18_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1624_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1625_run box27686_18_gram1625_left_eq box27686_18_gram1625_right_eq box27686_18_gram1626_checked box27686_18_gram1641_checked

private def box27686_18_gram1642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1624_right.bind (run row27686Orientation.signs 1 0x7043))).map Grid.toRows)
private def box27686_18_gram1642_run0 : Option (Grid 12) := box27686_18_gram1642_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1642_run0_eq : (box27686_18_gram1624_right.bind (run row27686Orientation.signs 1 0x7043)) = box27686_18_gram1642_run0 := by decide +kernel

private theorem box27686_18_gram1642_run : box27686_18_gram1624_right.bind (run row27686Orientation.signs 1 0x7043) = box27686_18_gram1642_run0 :=
  box27686_18_gram1642_run0_eq

def box27686_18_gram1642 : Tree 12 := .close 1 0x7043
private theorem box27686_18_gram1642_checked : box27686_18_gram1642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1624_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1642_run (by decide +kernel)

def box27686_18_gram1624 : Tree 12 := .split 0 0x0 3 7 (159662089699155) box27686_18_gram1625 box27686_18_gram1642
private theorem box27686_18_gram1624_checked : box27686_18_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1622_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1624_run box27686_18_gram1624_left_eq box27686_18_gram1624_right_eq box27686_18_gram1625_checked box27686_18_gram1642_checked

def box27686_18_gram1622 : Tree 12 := .split 4 0x3210213032a7a351 1 7 (-84195947443695) box27686_18_gram1623 box27686_18_gram1624
theorem box27686_18_gram1622_checked : box27686_18_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1552_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1622_run box27686_18_gram1622_left_eq box27686_18_gram1622_right_eq box27686_18_gram1623_checked box27686_18_gram1624_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
