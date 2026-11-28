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
private def box27686_20_gram1635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1609_right.bind (run row27686Orientation.signs 6 0xa273a03187a175a1a471a371))).map Grid.toRows)
private def box27686_20_gram1635_run0 : Option (Grid 12) := box27686_20_gram1635_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1635_run0_eq : (box27686_20_gram1609_right.bind (run row27686Orientation.signs 6 0xa273a03187a175a1a471a371)) = box27686_20_gram1635_run0 := by decide +kernel

private theorem box27686_20_gram1635_run : box27686_20_gram1609_right.bind (run row27686Orientation.signs 6 0xa273a03187a175a1a471a371) = box27686_20_gram1635_run0 :=
  box27686_20_gram1635_run0_eq

private def box27686_20_gram1635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1635_run0 0 0 3 7 (76987106416912) false).map Grid.toRows)
private def box27686_20_gram1635_left : Option (Grid 12) := box27686_20_gram1635_leftRows.map Grid.ofRows
private theorem box27686_20_gram1635_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1635_run0 0 0 3 7 (76987106416912) false = box27686_20_gram1635_left := by decide +kernel

private def box27686_20_gram1635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1635_run0 0 0 3 7 (76987106416912) true).map Grid.toRows)
private def box27686_20_gram1635_right : Option (Grid 12) := box27686_20_gram1635_rightRows.map Grid.ofRows
private theorem box27686_20_gram1635_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1635_run0 0 0 3 7 (76987106416912) true = box27686_20_gram1635_right := by decide +kernel

private def box27686_20_gram1636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1635_left.bind (run row27686Orientation.signs 14 0x637232a0a27332a0a27332a043a7a07376536372a072a37153717031))).map Grid.toRows)
private def box27686_20_gram1636_run0 : Option (Grid 12) := box27686_20_gram1636_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1636_run0_eq : (box27686_20_gram1635_left.bind (run row27686Orientation.signs 14 0x637232a0a27332a0a27332a043a7a07376536372a072a37153717031)) = box27686_20_gram1636_run0 := by decide +kernel

private theorem box27686_20_gram1636_run : box27686_20_gram1635_left.bind (run row27686Orientation.signs 14 0x637232a0a27332a0a27332a043a7a07376536372a072a37153717031) = box27686_20_gram1636_run0 :=
  box27686_20_gram1636_run0_eq

private def box27686_20_gram1636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1636_run0 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1636_left : Option (Grid 12) := box27686_20_gram1636_leftRows.map Grid.ofRows
private theorem box27686_20_gram1636_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1636_run0 0 0 1 7 (-35859546445317) false = box27686_20_gram1636_left := by decide +kernel

private def box27686_20_gram1636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1636_run0 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1636_right : Option (Grid 12) := box27686_20_gram1636_rightRows.map Grid.ofRows
private theorem box27686_20_gram1636_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1636_run0 0 0 1 7 (-35859546445317) true = box27686_20_gram1636_right := by decide +kernel

private def box27686_20_gram1637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1636_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a2732173a073a372762132a0974061a5a2732173a0739753a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_20_gram1637_run0 : Option (Grid 12) := box27686_20_gram1637_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1637_run0_eq : (box27686_20_gram1636_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a2732173a073a372762132a0974061a5a2732173a0739753a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031)) = box27686_20_gram1637_run0 := by decide +kernel

private def box27686_20_gram1637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1637_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a273))).map Grid.toRows)
private def box27686_20_gram1637_run32 : Option (Grid 12) := box27686_20_gram1637_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1637_run32_eq : (box27686_20_gram1637_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a273)) = box27686_20_gram1637_run32 := by decide +kernel

private def box27686_20_gram1637_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1637_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6))).map Grid.toRows)
private def box27686_20_gram1637_run64 : Option (Grid 12) := box27686_20_gram1637_run64Rows.map Grid.ofRows
private theorem box27686_20_gram1637_run64_eq : (box27686_20_gram1637_run32.bind (run row27686Orientation.signs 15 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6)) = box27686_20_gram1637_run64 := by decide +kernel

private theorem box27686_20_gram1637_run : box27686_20_gram1636_left.bind (run row27686Orientation.signs 79 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a2732173a073a372762132a0974061a5a2732173a0739753a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031) = box27686_20_gram1637_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a2732173a073a372762132a0974061a5a2732173a0739753a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031 box27686_20_gram1637_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a273 box27686_20_gram1637_run32_eq (box27686_20_gram1637_run64_eq))

def box27686_20_gram1637 : Tree 12 := .close 79 0x63b996b8b39898b6967186217621632132a0984086b996b884a782a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a021a7617587a3a2732173a073a372762132a0974061a5a2732173a0739753a6537653a372635280a153719541403132a032a7a2735273a0739143a07275a15471a371537143717031
private theorem box27686_20_gram1637_checked : box27686_20_gram1637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1636_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1637_run (by decide +kernel)

private def box27686_20_gram1638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1636_right.bind (run row27686Orientation.signs 11 0x21a7a273a37232712130321032a721a7a2732173a371))).map Grid.toRows)
private def box27686_20_gram1638_run0 : Option (Grid 12) := box27686_20_gram1638_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1638_run0_eq : (box27686_20_gram1636_right.bind (run row27686Orientation.signs 11 0x21a7a273a37232712130321032a721a7a2732173a371)) = box27686_20_gram1638_run0 := by decide +kernel

private theorem box27686_20_gram1638_run : box27686_20_gram1636_right.bind (run row27686Orientation.signs 11 0x21a7a273a37232712130321032a721a7a2732173a371) = box27686_20_gram1638_run0 :=
  box27686_20_gram1638_run0_eq

def box27686_20_gram1638 : Tree 12 := .close 11 0x21a7a273a37232712130321032a721a7a2732173a371
private theorem box27686_20_gram1638_checked : box27686_20_gram1638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1636_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1638_run (by decide +kernel)

def box27686_20_gram1636 : Tree 12 := .split 14 0x637232a0a27332a0a27332a043a7a07376536372a072a37153717031 1 7 (-35859546445317) box27686_20_gram1637 box27686_20_gram1638
private theorem box27686_20_gram1636_checked : box27686_20_gram1636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1635_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1636_run box27686_20_gram1636_left_eq box27686_20_gram1636_right_eq box27686_20_gram1637_checked box27686_20_gram1638_checked

private def box27686_20_gram1639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1635_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0))).map Grid.toRows)
private def box27686_20_gram1639_run0 : Option (Grid 12) := box27686_20_gram1639_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1639_run0_eq : (box27686_20_gram1635_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0)) = box27686_20_gram1639_run0 := by decide +kernel

private theorem box27686_20_gram1639_run : box27686_20_gram1635_right.bind (run row27686Orientation.signs 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0) = box27686_20_gram1639_run0 :=
  box27686_20_gram1639_run0_eq

def box27686_20_gram1639 : Tree 12 := .close 24 0x312032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0
private theorem box27686_20_gram1639_checked : box27686_20_gram1639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1635_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1639_run (by decide +kernel)

def box27686_20_gram1635 : Tree 12 := .split 6 0xa273a03187a175a1a471a371 3 7 (76987106416912) box27686_20_gram1636 box27686_20_gram1639
theorem box27686_20_gram1635_checked : box27686_20_gram1635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1609_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1635_run box27686_20_gram1635_left_eq box27686_20_gram1635_right_eq box27686_20_gram1636_checked box27686_20_gram1639_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
