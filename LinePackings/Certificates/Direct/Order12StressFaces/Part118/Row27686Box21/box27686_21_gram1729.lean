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
private def box27686_21_gram1729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1701_right.bind (run row27686Orientation.signs 10 0xa27332a0a273a03182a787a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1729_run0 : Option (Grid 12) := box27686_21_gram1729_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1729_run0_eq : (box27686_21_gram1701_right.bind (run row27686Orientation.signs 10 0xa27332a0a273a03182a787a175a154a1a471a371)) = box27686_21_gram1729_run0 := by decide +kernel

private theorem box27686_21_gram1729_run : box27686_21_gram1701_right.bind (run row27686Orientation.signs 10 0xa27332a0a273a03182a787a175a154a1a471a371) = box27686_21_gram1729_run0 :=
  box27686_21_gram1729_run0_eq

private def box27686_21_gram1729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1729_run0 0 0 3 7 (77331724767431) false).map Grid.toRows)
private def box27686_21_gram1729_left : Option (Grid 12) := box27686_21_gram1729_leftRows.map Grid.ofRows
private theorem box27686_21_gram1729_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1729_run0 0 0 3 7 (77331724767431) false = box27686_21_gram1729_left := by decide +kernel

private def box27686_21_gram1729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1729_run0 0 0 3 7 (77331724767431) true).map Grid.toRows)
private def box27686_21_gram1729_right : Option (Grid 12) := box27686_21_gram1729_rightRows.map Grid.ofRows
private theorem box27686_21_gram1729_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1729_run0 0 0 3 7 (77331724767431) true = box27686_21_gram1729_right := by decide +kernel

private def box27686_21_gram1730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1729_left.bind (run row27686Orientation.signs 10 0x637276a232a0a273a03132a043a7a072a3717031))).map Grid.toRows)
private def box27686_21_gram1730_run0 : Option (Grid 12) := box27686_21_gram1730_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1730_run0_eq : (box27686_21_gram1729_left.bind (run row27686Orientation.signs 10 0x637276a232a0a273a03132a043a7a072a3717031)) = box27686_21_gram1730_run0 := by decide +kernel

private theorem box27686_21_gram1730_run : box27686_21_gram1729_left.bind (run row27686Orientation.signs 10 0x637276a232a0a273a03132a043a7a072a3717031) = box27686_21_gram1730_run0 :=
  box27686_21_gram1730_run0_eq

private def box27686_21_gram1730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1730_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1730_left : Option (Grid 12) := box27686_21_gram1730_leftRows.map Grid.ofRows
private theorem box27686_21_gram1730_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1730_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1730_left := by decide +kernel

private def box27686_21_gram1730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1730_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1730_right : Option (Grid 12) := box27686_21_gram1730_rightRows.map Grid.ofRows
private theorem box27686_21_gram1730_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1730_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1730_right := by decide +kernel

private def box27686_21_gram1731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1730_left.bind (run row27686Orientation.signs 32 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073a372762132a021a761a5a273a0739753a6537653a372635280a15371954153419731403132a0213032a7a2735273a0739143a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1731_run0 : Option (Grid 12) := box27686_21_gram1731_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1731_run0_eq : (box27686_21_gram1730_left.bind (run row27686Orientation.signs 32 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073a372762132a021a761a5a273a0739753a6537653a372635280a15371954153419731403132a0213032a7a2735273a0739143a07275a15471a371537143717031)) = box27686_21_gram1731_run0 := by decide +kernel

private def box27686_21_gram1731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1731_run0.bind (run row27686Orientation.signs 32 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073))).map Grid.toRows)
private def box27686_21_gram1731_run32 : Option (Grid 12) := box27686_21_gram1731_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1731_run32_eq : (box27686_21_gram1731_run0.bind (run row27686Orientation.signs 32 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073)) = box27686_21_gram1731_run32 := by decide +kernel

private def box27686_21_gram1731_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1731_run32.bind (run row27686Orientation.signs 31 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b66175))).map Grid.toRows)
private def box27686_21_gram1731_run64 : Option (Grid 12) := box27686_21_gram1731_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1731_run64_eq : (box27686_21_gram1731_run32.bind (run row27686Orientation.signs 31 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b66175)) = box27686_21_gram1731_run64 := by decide +kernel

private theorem box27686_21_gram1731_run : box27686_21_gram1730_left.bind (run row27686Orientation.signs 95 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073a372762132a021a761a5a273a0739753a6537653a372635280a15371954153419731403132a0213032a7a2735273a0739143a07275a15471a371537143717031) = box27686_21_gram1731_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073a372762132a021a761a5a273a0739753a6537653a372635280a15371954153419731403132a0213032a7a2735273a0739143a07275a15471a371537143717031 box27686_21_gram1731_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073 box27686_21_gram1731_run32_eq (box27686_21_gram1731_run64_eq))

def box27686_21_gram1731 : Tree 12 := .close 95 0xa653a382a632826186b963b996b8b39898b66175984086b996b884a798b687a382a3a37287a1967186217621632132a0984096b884a782a721a798b6617587a382a3a273817321738073a37287a196718621762132a0984084a721a7617587a382a3a273827381732173a0738073a372762132a0617587a3a2732173a073a372762132a021a761a5a273a0739753a6537653a372635280a15371954153419731403132a0213032a7a2735273a0739143a07275a15471a371537143717031
private theorem box27686_21_gram1731_checked : box27686_21_gram1731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1730_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1731_run (by decide +kernel)

private def box27686_21_gram1732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1730_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031))).map Grid.toRows)
private def box27686_21_gram1732_run0 : Option (Grid 12) := box27686_21_gram1732_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1732_run0_eq : (box27686_21_gram1730_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031)) = box27686_21_gram1732_run0 := by decide +kernel

private theorem box27686_21_gram1732_run : box27686_21_gram1730_right.bind (run row27686Orientation.signs 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031) = box27686_21_gram1732_run0 :=
  box27686_21_gram1732_run0_eq

def box27686_21_gram1732 : Tree 12 := .close 15 0x21a7a273a372a32132a02130321032a721a7a2732173a073a072a3717031
private theorem box27686_21_gram1732_checked : box27686_21_gram1732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1730_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1732_run (by decide +kernel)

def box27686_21_gram1730 : Tree 12 := .split 10 0x637276a232a0a273a03132a043a7a072a3717031 1 7 (-36381919437511) box27686_21_gram1731 box27686_21_gram1732
private theorem box27686_21_gram1730_checked : box27686_21_gram1730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1729_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1730_run box27686_21_gram1730_left_eq box27686_21_gram1730_right_eq box27686_21_gram1731_checked box27686_21_gram1732_checked

private def box27686_21_gram1733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1729_right.bind (run row27686Orientation.signs 29 0x21a721a3a273a372a321321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0))).map Grid.toRows)
private def box27686_21_gram1733_run0 : Option (Grid 12) := box27686_21_gram1733_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1733_run0_eq : (box27686_21_gram1729_right.bind (run row27686Orientation.signs 29 0x21a721a3a273a372a321321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0)) = box27686_21_gram1733_run0 := by decide +kernel

private theorem box27686_21_gram1733_run : box27686_21_gram1729_right.bind (run row27686Orientation.signs 29 0x21a721a3a273a372a321321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0) = box27686_21_gram1733_run0 :=
  box27686_21_gram1733_run0_eq

def box27686_21_gram1733 : Tree 12 := .close 29 0x21a721a3a273a372a321321032a721a7a273a372a3212130321021a7a273a3722130321021a7a27332a0213032a7a273a073a072a371703132a0
private theorem box27686_21_gram1733_checked : box27686_21_gram1733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1729_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1733_run (by decide +kernel)

def box27686_21_gram1729 : Tree 12 := .split 10 0xa27332a0a273a03182a787a175a154a1a471a371 3 7 (77331724767431) box27686_21_gram1730 box27686_21_gram1733
theorem box27686_21_gram1729_checked : box27686_21_gram1729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1701_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1729_run box27686_21_gram1729_left_eq box27686_21_gram1729_right_eq box27686_21_gram1730_checked box27686_21_gram1733_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
