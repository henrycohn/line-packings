module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1395_right.bind (run row27686Orientation.signs 12 0xa27332a0a273a03132a082a7a27387a175a1a471a371a031))).map Grid.toRows)
private def box27686_17_gram1413_run0 : Option (Grid 12) := box27686_17_gram1413_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1413_run0_eq : (box27686_17_gram1395_right.bind (run row27686Orientation.signs 12 0xa27332a0a273a03132a082a7a27387a175a1a471a371a031)) = box27686_17_gram1413_run0 := by decide +kernel

private theorem box27686_17_gram1413_run : box27686_17_gram1395_right.bind (run row27686Orientation.signs 12 0xa27332a0a273a03132a082a7a27387a175a1a471a371a031) = box27686_17_gram1413_run0 :=
  box27686_17_gram1413_run0_eq

private def box27686_17_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1413_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram1413_left : Option (Grid 12) := box27686_17_gram1413_leftRows.map Grid.ofRows
private theorem box27686_17_gram1413_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1413_run0 0 0 3 7 (75957669076354) false = box27686_17_gram1413_left := by decide +kernel

private def box27686_17_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1413_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram1413_right : Option (Grid 12) := box27686_17_gram1413_rightRows.map Grid.ofRows
private theorem box27686_17_gram1413_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1413_run0 0 0 3 7 (75957669076354) true = box27686_17_gram1413_right := by decide +kernel

private def box27686_17_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1413_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a27332a043a7a073a072a3717031))).map Grid.toRows)
private def box27686_17_gram1414_run0 : Option (Grid 12) := box27686_17_gram1414_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1414_run0_eq : (box27686_17_gram1413_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a27332a043a7a073a072a3717031)) = box27686_17_gram1414_run0 := by decide +kernel

private theorem box27686_17_gram1414_run : box27686_17_gram1413_left.bind (run row27686Orientation.signs 10 0x32a0a27332a0a27332a043a7a073a072a3717031) = box27686_17_gram1414_run0 :=
  box27686_17_gram1414_run0_eq

private def box27686_17_gram1414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1414_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram1414_left : Option (Grid 12) := box27686_17_gram1414_leftRows.map Grid.ofRows
private theorem box27686_17_gram1414_left_eq : splitChild? row27686Orientation.signs box27686_17_gram1414_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram1414_left := by decide +kernel

private def box27686_17_gram1414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram1414_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram1414_right : Option (Grid 12) := box27686_17_gram1414_rightRows.map Grid.ofRows
private theorem box27686_17_gram1414_right_eq : splitChild? row27686Orientation.signs box27686_17_gram1414_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram1414_right := by decide +kernel

private def box27686_17_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1414_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031))).map Grid.toRows)
private def box27686_17_gram1415_run0 : Option (Grid 12) := box27686_17_gram1415_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1415_run0_eq : (box27686_17_gram1414_left.bind (run row27686Orientation.signs 32 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031)) = box27686_17_gram1415_run0 := by decide +kernel

private def box27686_17_gram1415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1415_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a0))).map Grid.toRows)
private def box27686_17_gram1415_run32 : Option (Grid 12) := box27686_17_gram1415_run32Rows.map Grid.ofRows
private theorem box27686_17_gram1415_run32_eq : (box27686_17_gram1415_run0.bind (run row27686Orientation.signs 32 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a0)) = box27686_17_gram1415_run32 := by decide +kernel

private theorem box27686_17_gram1415_run : box27686_17_gram1414_left.bind (run row27686Orientation.signs 64 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031) = box27686_17_gram1415_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031 box27686_17_gram1415_run0_eq (box27686_17_gram1415_run32_eq)

def box27686_17_gram1415 : Tree 12 := .close 64 0x826186b996b898b6617575a382a3a27381732173a37287a196718621762132a0984084a721a7617587a375a382a380a3a273827381732173a073a372762132a021a761a587a3a2732173a0739753a6537653a372635280a15371954153419731403132a0632032a7a2735273a0739143a072607275a15471a371537143717031
private theorem box27686_17_gram1415_checked : box27686_17_gram1415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1414_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1415_run (by decide +kernel)

private def box27686_17_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1414_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371))).map Grid.toRows)
private def box27686_17_gram1416_run0 : Option (Grid 12) := box27686_17_gram1416_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1416_run0_eq : (box27686_17_gram1414_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371)) = box27686_17_gram1416_run0 := by decide +kernel

private theorem box27686_17_gram1416_run : box27686_17_gram1414_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a371) = box27686_17_gram1416_run0 :=
  box27686_17_gram1416_run0_eq

def box27686_17_gram1416 : Tree 12 := .close 5 0x312032a721a7a273a371
private theorem box27686_17_gram1416_checked : box27686_17_gram1416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1414_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1416_run (by decide +kernel)

def box27686_17_gram1414 : Tree 12 := .split 10 0x32a0a27332a0a27332a043a7a073a072a3717031 1 7 (-34295154944767) box27686_17_gram1415 box27686_17_gram1416
private theorem box27686_17_gram1414_checked : box27686_17_gram1414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1413_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1414_run box27686_17_gram1414_left_eq box27686_17_gram1414_right_eq box27686_17_gram1415_checked box27686_17_gram1416_checked

private def box27686_17_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram1413_right.bind (run row27686Orientation.signs 28 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a02130321032a721a7a273a073a072a371703132a02130))).map Grid.toRows)
private def box27686_17_gram1417_run0 : Option (Grid 12) := box27686_17_gram1417_run0Rows.map Grid.ofRows
private theorem box27686_17_gram1417_run0_eq : (box27686_17_gram1413_right.bind (run row27686Orientation.signs 28 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a02130321032a721a7a273a073a072a371703132a02130)) = box27686_17_gram1417_run0 := by decide +kernel

private theorem box27686_17_gram1417_run : box27686_17_gram1413_right.bind (run row27686Orientation.signs 28 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a02130321032a721a7a273a073a072a371703132a02130) = box27686_17_gram1417_run0 :=
  box27686_17_gram1417_run0_eq

def box27686_17_gram1417 : Tree 12 := .close 28 0x321032a721a7a273a372a3212130321021a7a273a3722130321021a7a273a37232a02130321032a721a7a273a073a072a371703132a02130
private theorem box27686_17_gram1417_checked : box27686_17_gram1417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1413_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram1417_run (by decide +kernel)

def box27686_17_gram1413 : Tree 12 := .split 12 0xa27332a0a273a03132a082a7a27387a175a1a471a371a031 3 7 (75957669076354) box27686_17_gram1414 box27686_17_gram1417
theorem box27686_17_gram1413_checked : box27686_17_gram1413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram1395_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram1413_run box27686_17_gram1413_left_eq box27686_17_gram1413_right_eq box27686_17_gram1414_checked box27686_17_gram1417_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
