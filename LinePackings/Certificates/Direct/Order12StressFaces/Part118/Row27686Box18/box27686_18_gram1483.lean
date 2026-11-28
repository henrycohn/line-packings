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
private def box27686_18_gram1483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1461_right.bind (run row27686Orientation.signs 10 0xa27332a0a03182a7a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram1483_run0 : Option (Grid 12) := box27686_18_gram1483_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1483_run0_eq : (box27686_18_gram1461_right.bind (run row27686Orientation.signs 10 0xa27332a0a03182a7a27387a175a154a1a471a371)) = box27686_18_gram1483_run0 := by decide +kernel

private theorem box27686_18_gram1483_run : box27686_18_gram1461_right.bind (run row27686Orientation.signs 10 0xa27332a0a03182a7a27387a175a154a1a471a371) = box27686_18_gram1483_run0 :=
  box27686_18_gram1483_run0_eq

private def box27686_18_gram1483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1483_run0 0 0 3 7 (76300079227523) false).map Grid.toRows)
private def box27686_18_gram1483_left : Option (Grid 12) := box27686_18_gram1483_leftRows.map Grid.ofRows
private theorem box27686_18_gram1483_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1483_run0 0 0 3 7 (76300079227523) false = box27686_18_gram1483_left := by decide +kernel

private def box27686_18_gram1483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1483_run0 0 0 3 7 (76300079227523) true).map Grid.toRows)
private def box27686_18_gram1483_right : Option (Grid 12) := box27686_18_gram1483_rightRows.map Grid.ofRows
private theorem box27686_18_gram1483_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1483_run0 0 0 3 7 (76300079227523) true = box27686_18_gram1483_right := by decide +kernel

private def box27686_18_gram1484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1483_left.bind (run row27686Orientation.signs 10 0x32a0a27332a043a7a273a073a072a371703132a0))).map Grid.toRows)
private def box27686_18_gram1484_run0 : Option (Grid 12) := box27686_18_gram1484_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1484_run0_eq : (box27686_18_gram1483_left.bind (run row27686Orientation.signs 10 0x32a0a27332a043a7a273a073a072a371703132a0)) = box27686_18_gram1484_run0 := by decide +kernel

private theorem box27686_18_gram1484_run : box27686_18_gram1483_left.bind (run row27686Orientation.signs 10 0x32a0a27332a043a7a273a073a072a371703132a0) = box27686_18_gram1484_run0 :=
  box27686_18_gram1484_run0_eq

private def box27686_18_gram1484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1484_run0 0 0 1 7 (-34816164198943) false).map Grid.toRows)
private def box27686_18_gram1484_left : Option (Grid 12) := box27686_18_gram1484_leftRows.map Grid.ofRows
private theorem box27686_18_gram1484_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1484_run0 0 0 1 7 (-34816164198943) false = box27686_18_gram1484_left := by decide +kernel

private def box27686_18_gram1484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1484_run0 0 0 1 7 (-34816164198943) true).map Grid.toRows)
private def box27686_18_gram1484_right : Option (Grid 12) := box27686_18_gram1484_rightRows.map Grid.ofRows
private theorem box27686_18_gram1484_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1484_run0 0 0 1 7 (-34816164198943) true = box27686_18_gram1484_right := by decide +kernel

private def box27686_18_gram1485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1484_left.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031))).map Grid.toRows)
private def box27686_18_gram1485_run0 : Option (Grid 12) := box27686_18_gram1485_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1485_run0_eq : (box27686_18_gram1484_left.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031)) = box27686_18_gram1485_run0 := by decide +kernel

private def box27686_18_gram1485_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1485_run0.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a0))).map Grid.toRows)
private def box27686_18_gram1485_run32 : Option (Grid 12) := box27686_18_gram1485_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1485_run32_eq : (box27686_18_gram1485_run0.bind (run row27686Orientation.signs 32 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a0)) = box27686_18_gram1485_run32 := by decide +kernel

private def box27686_18_gram1485_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1485_run32.bind (run row27686Orientation.signs 2 0x216552a3))).map Grid.toRows)
private def box27686_18_gram1485_run64 : Option (Grid 12) := box27686_18_gram1485_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1485_run64_eq : (box27686_18_gram1485_run32.bind (run row27686Orientation.signs 2 0x216552a3)) = box27686_18_gram1485_run64 := by decide +kernel

private theorem box27686_18_gram1485_run : box27686_18_gram1484_left.bind (run row27686Orientation.signs 66 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031) = box27686_18_gram1485_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031 box27686_18_gram1485_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a0 box27686_18_gram1485_run32_eq (box27686_18_gram1485_run64_eq))

def box27686_18_gram1485 : Tree 12 := .close 66 0x216552a3a273a38261828132826186b996b898b6617582a3a2738173a37296718621762132a0984084a721a7617587a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031
private theorem box27686_18_gram1485_checked : box27686_18_gram1485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1484_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1485_run (by decide +kernel)

private def box27686_18_gram1486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1484_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_18_gram1486_run0 : Option (Grid 12) := box27686_18_gram1486_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1486_run0_eq : (box27686_18_gram1484_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_18_gram1486_run0 := by decide +kernel

private theorem box27686_18_gram1486_run : box27686_18_gram1484_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_18_gram1486_run0 :=
  box27686_18_gram1486_run0_eq

def box27686_18_gram1486 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_18_gram1486_checked : box27686_18_gram1486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1484_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1486_run (by decide +kernel)

def box27686_18_gram1484 : Tree 12 := .split 10 0x32a0a27332a043a7a273a073a072a371703132a0 1 7 (-34816164198943) box27686_18_gram1485 box27686_18_gram1486
private theorem box27686_18_gram1484_checked : box27686_18_gram1484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1483_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1484_run box27686_18_gram1484_left_eq box27686_18_gram1484_right_eq box27686_18_gram1485_checked box27686_18_gram1486_checked

private def box27686_18_gram1487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1483_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a072a371703132a0))).map Grid.toRows)
private def box27686_18_gram1487_run0 : Option (Grid 12) := box27686_18_gram1487_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1487_run0_eq : (box27686_18_gram1483_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a072a371703132a0)) = box27686_18_gram1487_run0 := by decide +kernel

private theorem box27686_18_gram1487_run : box27686_18_gram1483_right.bind (run row27686Orientation.signs 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a072a371703132a0) = box27686_18_gram1487_run0 :=
  box27686_18_gram1487_run0_eq

def box27686_18_gram1487 : Tree 12 := .close 23 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a072a371703132a0
private theorem box27686_18_gram1487_checked : box27686_18_gram1487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1483_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1487_run (by decide +kernel)

def box27686_18_gram1483 : Tree 12 := .split 10 0xa27332a0a03182a7a27387a175a154a1a471a371 3 7 (76300079227523) box27686_18_gram1484 box27686_18_gram1487
theorem box27686_18_gram1483_checked : box27686_18_gram1483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1461_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1483_run box27686_18_gram1483_left_eq box27686_18_gram1483_right_eq box27686_18_gram1484_checked box27686_18_gram1487_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
