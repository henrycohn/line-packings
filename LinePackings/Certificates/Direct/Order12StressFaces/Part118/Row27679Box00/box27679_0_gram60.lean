module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box00.Bounds

/-! # Gram checks for row 27679 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_0_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram59_left.bind (run row27679Orientation.signs 3 0xb184b1939143))).map Grid.toRows)
private def box27679_0_gram60_run0 : Option (Grid 12) := box27679_0_gram60_run0Rows.map Grid.ofRows
private theorem box27679_0_gram60_run0_eq : (box27679_0_gram59_left.bind (run row27679Orientation.signs 3 0xb184b1939143)) = box27679_0_gram60_run0 := by decide +kernel

private theorem box27679_0_gram60_run : box27679_0_gram59_left.bind (run row27679Orientation.signs 3 0xb184b1939143) = box27679_0_gram60_run0 :=
  box27679_0_gram60_run0_eq

private def box27679_0_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram60_run0 0 0 1 7 (-79918759240297) false).map Grid.toRows)
private def box27679_0_gram60_left : Option (Grid 12) := box27679_0_gram60_leftRows.map Grid.ofRows
private theorem box27679_0_gram60_left_eq : splitChild? row27679Orientation.signs box27679_0_gram60_run0 0 0 1 7 (-79918759240297) false = box27679_0_gram60_left := by decide +kernel

private def box27679_0_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram60_run0 0 0 1 7 (-79918759240297) true).map Grid.toRows)
private def box27679_0_gram60_right : Option (Grid 12) := box27679_0_gram60_rightRows.map Grid.ofRows
private theorem box27679_0_gram60_right_eq : splitChild? row27679Orientation.signs box27679_0_gram60_run0 0 0 1 7 (-79918759240297) true = box27679_0_gram60_right := by decide +kernel

private theorem box27679_0_gram61_run : box27679_0_gram60_left.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram60_left :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram60_left

private def box27679_0_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram60_left 0 0 3 4 (142885472278972) false).map Grid.toRows)
private def box27679_0_gram61_left : Option (Grid 12) := box27679_0_gram61_leftRows.map Grid.ofRows
private theorem box27679_0_gram61_left_eq : splitChild? row27679Orientation.signs box27679_0_gram60_left 0 0 3 4 (142885472278972) false = box27679_0_gram61_left := by decide +kernel

private def box27679_0_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram60_left 0 0 3 4 (142885472278972) true).map Grid.toRows)
private def box27679_0_gram61_right : Option (Grid 12) := box27679_0_gram61_rightRows.map Grid.ofRows
private theorem box27679_0_gram61_right_eq : splitChild? row27679Orientation.signs box27679_0_gram60_left 0 0 3 4 (142885472278972) true = box27679_0_gram61_right := by decide +kernel

private def box27679_0_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram61_left.bind (run row27679Orientation.signs 4 0x9043b04154314031))).map Grid.toRows)
private def box27679_0_gram62_run0 : Option (Grid 12) := box27679_0_gram62_run0Rows.map Grid.ofRows
private theorem box27679_0_gram62_run0_eq : (box27679_0_gram61_left.bind (run row27679Orientation.signs 4 0x9043b04154314031)) = box27679_0_gram62_run0 := by decide +kernel

private theorem box27679_0_gram62_run : box27679_0_gram61_left.bind (run row27679Orientation.signs 4 0x9043b04154314031) = box27679_0_gram62_run0 :=
  box27679_0_gram62_run0_eq

private def box27679_0_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram62_run0 0 0 1 7 (-90970239434695) false).map Grid.toRows)
private def box27679_0_gram62_left : Option (Grid 12) := box27679_0_gram62_leftRows.map Grid.ofRows
private theorem box27679_0_gram62_left_eq : splitChild? row27679Orientation.signs box27679_0_gram62_run0 0 0 1 7 (-90970239434695) false = box27679_0_gram62_left := by decide +kernel

private def box27679_0_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram62_run0 0 0 1 7 (-90970239434695) true).map Grid.toRows)
private def box27679_0_gram62_right : Option (Grid 12) := box27679_0_gram62_rightRows.map Grid.ofRows
private theorem box27679_0_gram62_right_eq : splitChild? row27679Orientation.signs box27679_0_gram62_run0 0 0 1 7 (-90970239434695) true = box27679_0_gram62_right := by decide +kernel

private def box27679_0_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram62_left.bind (run row27679Orientation.signs 15 0x217397403210a89721737031984097403210217380738271754173417041))).map Grid.toRows)
private def box27679_0_gram63_run0 : Option (Grid 12) := box27679_0_gram63_run0Rows.map Grid.ofRows
private theorem box27679_0_gram63_run0_eq : (box27679_0_gram62_left.bind (run row27679Orientation.signs 15 0x217397403210a89721737031984097403210217380738271754173417041)) = box27679_0_gram63_run0 := by decide +kernel

private theorem box27679_0_gram63_run : box27679_0_gram62_left.bind (run row27679Orientation.signs 15 0x217397403210a89721737031984097403210217380738271754173417041) = box27679_0_gram63_run0 :=
  box27679_0_gram63_run0_eq

private def box27679_0_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram63_run0 0 0 3 4 (132673497817893) false).map Grid.toRows)
private def box27679_0_gram63_left : Option (Grid 12) := box27679_0_gram63_leftRows.map Grid.ofRows
private theorem box27679_0_gram63_left_eq : splitChild? row27679Orientation.signs box27679_0_gram63_run0 0 0 3 4 (132673497817893) false = box27679_0_gram63_left := by decide +kernel

private def box27679_0_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram63_run0 0 0 3 4 (132673497817893) true).map Grid.toRows)
private def box27679_0_gram63_right : Option (Grid 12) := box27679_0_gram63_rightRows.map Grid.ofRows
private theorem box27679_0_gram63_right_eq : splitChild? row27679Orientation.signs box27679_0_gram63_run0 0 0 3 4 (132673497817893) true = box27679_0_gram63_right := by decide +kernel

private def box27679_0_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram63_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a453548184715341a49085ba75baa397a097a387a08781939843b543b781847154719741a8212180b340b184b084819382738073756398439143904380433271754173417041543140313210))).map Grid.toRows)
private def box27679_0_gram64_run0 : Option (Grid 12) := box27679_0_gram64_run0Rows.map Grid.ofRows
private theorem box27679_0_gram64_run0_eq : (box27679_0_gram63_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a453548184715341a49085ba75baa397a097a387a08781939843b543b781847154719741a8212180b340b184b084819382738073756398439143904380433271754173417041543140313210)) = box27679_0_gram64_run0 := by decide +kernel

private def box27679_0_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram64_run0.bind (run row27679Orientation.signs 9 0xa175a17475a3a453548184715341a49085ba))).map Grid.toRows)
private def box27679_0_gram64_run32 : Option (Grid 12) := box27679_0_gram64_run32Rows.map Grid.ofRows
private theorem box27679_0_gram64_run32_eq : (box27679_0_gram64_run0.bind (run row27679Orientation.signs 9 0xa175a17475a3a453548184715341a49085ba)) = box27679_0_gram64_run32 := by decide +kernel

private theorem box27679_0_gram64_run : box27679_0_gram63_left.bind (run row27679Orientation.signs 41 0xa175a17475a3a453548184715341a49085ba75baa397a097a387a08781939843b543b781847154719741a8212180b340b184b084819382738073756398439143904380433271754173417041543140313210) = box27679_0_gram64_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa175a17475a3a453548184715341a49085ba75baa397a097a387a08781939843b543b781847154719741a8212180b340b184b084819382738073756398439143904380433271754173417041543140313210 box27679_0_gram64_run0_eq (box27679_0_gram64_run32_eq)

def box27679_0_gram64 : Tree 12 := .close 41 0xa175a17475a3a453548184715341a49085ba75baa397a097a387a08781939843b543b781847154719741a8212180b340b184b084819382738073756398439143904380433271754173417041543140313210
private theorem box27679_0_gram64_checked : box27679_0_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram63_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram64_run (by decide +kernel)

private def box27679_0_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram63_right.bind (run row27679Orientation.signs 32 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b67382732173b5437632a132b781847154719741a821218082703270b7409740b340a397a387b384b184b084819398738073756376539843914390438043734170414031))).map Grid.toRows)
private def box27679_0_gram65_run0 : Option (Grid 12) := box27679_0_gram65_run0Rows.map Grid.ofRows
private theorem box27679_0_gram65_run0_eq : (box27679_0_gram63_right.bind (run row27679Orientation.signs 32 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b67382732173b5437632a132b781847154719741a821218082703270b7409740b340a397a387b384b184b084819398738073756376539843914390438043734170414031)) = box27679_0_gram65_run0 := by decide +kernel

private def box27679_0_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram65_run0.bind (run row27679Orientation.signs 32 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b6738273))).map Grid.toRows)
private def box27679_0_gram65_run32 : Option (Grid 12) := box27679_0_gram65_run32Rows.map Grid.ofRows
private theorem box27679_0_gram65_run32_eq : (box27679_0_gram65_run0.bind (run row27679Orientation.signs 32 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b6738273)) = box27679_0_gram65_run32 := by decide +kernel

private def box27679_0_gram65_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram65_run32.bind (run row27679Orientation.signs 3 0xa37553a475a3))).map Grid.toRows)
private def box27679_0_gram65_run64 : Option (Grid 12) := box27679_0_gram65_run64Rows.map Grid.ofRows
private theorem box27679_0_gram65_run64_eq : (box27679_0_gram65_run32.bind (run row27679Orientation.signs 3 0xa37553a475a3)) = box27679_0_gram65_run64 := by decide +kernel

private theorem box27679_0_gram65_run : box27679_0_gram63_right.bind (run row27679Orientation.signs 67 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b67382732173b5437632a132b781847154719741a821218082703270b7409740b340a397a387b384b184b084819398738073756376539843914390438043734170414031) = box27679_0_gram65_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b67382732173b5437632a132b781847154719741a821218082703270b7409740b340a397a387b384b184b084819398738073756376539843914390438043734170414031 box27679_0_gram65_run0_eq (run_from_eq row27679Orientation.signs 32 3 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b6738273 box27679_0_gram65_run32_eq (box27679_0_gram65_run64_eq))

def box27679_0_gram65 : Tree 12 := .close 67 0xa37553a475a3a4535481a471a3715371a34175ba85a7a387a187b796a175b68475a38673b543847154716431a821862175ba86b96497a3976197a387b38481939873b67382732173b5437632a132b781847154719741a821218082703270b7409740b340a397a387b384b184b084819398738073756376539843914390438043734170414031
private theorem box27679_0_gram65_checked : box27679_0_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram63_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram65_run (by decide +kernel)

def box27679_0_gram63 : Tree 12 := .split 15 0x217397403210a89721737031984097403210217380738271754173417041 3 4 (132673497817893) box27679_0_gram64 box27679_0_gram65
private theorem box27679_0_gram63_checked : box27679_0_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram62_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram63_run box27679_0_gram63_left_eq box27679_0_gram63_right_eq box27679_0_gram64_checked box27679_0_gram65_checked

private def box27679_0_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram62_right.bind (run row27679Orientation.signs 5 0x70319840807373417041))).map Grid.toRows)
private def box27679_0_gram66_run0 : Option (Grid 12) := box27679_0_gram66_run0Rows.map Grid.ofRows
private theorem box27679_0_gram66_run0_eq : (box27679_0_gram62_right.bind (run row27679Orientation.signs 5 0x70319840807373417041)) = box27679_0_gram66_run0 := by decide +kernel

private theorem box27679_0_gram66_run : box27679_0_gram62_right.bind (run row27679Orientation.signs 5 0x70319840807373417041) = box27679_0_gram66_run0 :=
  box27679_0_gram66_run0_eq

private def box27679_0_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram66_run0 0 0 3 4 (132673497817893) false).map Grid.toRows)
private def box27679_0_gram66_left : Option (Grid 12) := box27679_0_gram66_leftRows.map Grid.ofRows
private theorem box27679_0_gram66_left_eq : splitChild? row27679Orientation.signs box27679_0_gram66_run0 0 0 3 4 (132673497817893) false = box27679_0_gram66_left := by decide +kernel

private def box27679_0_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram66_run0 0 0 3 4 (132673497817893) true).map Grid.toRows)
private def box27679_0_gram66_right : Option (Grid 12) := box27679_0_gram66_rightRows.map Grid.ofRows
private theorem box27679_0_gram66_right_eq : splitChild? row27679Orientation.signs box27679_0_gram66_run0 0 0 3 4 (132673497817893) true = box27679_0_gram66_right := by decide +kernel

private def box27679_0_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram66_left.bind (run row27679Orientation.signs 32 0xa17575837581534185baa8b7a187a854b5438543b7815481847185baa8b781939843b543b78184715471b340b0848193b783807375639843914375417341704154314031))).map Grid.toRows)
private def box27679_0_gram67_run0 : Option (Grid 12) := box27679_0_gram67_run0Rows.map Grid.ofRows
private theorem box27679_0_gram67_run0_eq : (box27679_0_gram66_left.bind (run row27679Orientation.signs 32 0xa17575837581534185baa8b7a187a854b5438543b7815481847185baa8b781939843b543b78184715471b340b0848193b783807375639843914375417341704154314031)) = box27679_0_gram67_run0 := by decide +kernel

private def box27679_0_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram67_run0.bind (run row27679Orientation.signs 2 0xa1757583))).map Grid.toRows)
private def box27679_0_gram67_run32 : Option (Grid 12) := box27679_0_gram67_run32Rows.map Grid.ofRows
private theorem box27679_0_gram67_run32_eq : (box27679_0_gram67_run0.bind (run row27679Orientation.signs 2 0xa1757583)) = box27679_0_gram67_run32 := by decide +kernel

private theorem box27679_0_gram67_run : box27679_0_gram66_left.bind (run row27679Orientation.signs 34 0xa17575837581534185baa8b7a187a854b5438543b7815481847185baa8b781939843b543b78184715471b340b0848193b783807375639843914375417341704154314031) = box27679_0_gram67_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0xa17575837581534185baa8b7a187a854b5438543b7815481847185baa8b781939843b543b78184715471b340b0848193b783807375639843914375417341704154314031 box27679_0_gram67_run0_eq (box27679_0_gram67_run32_eq)

def box27679_0_gram67 : Tree 12 := .close 34 0xa17575837581534185baa8b7a187a854b5438543b7815481847185baa8b781939843b543b78184715471b340b0848193b783807375639843914375417341704154314031
private theorem box27679_0_gram67_checked : box27679_0_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram66_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram67_run (by decide +kernel)

private def box27679_0_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram66_right.bind (run row27679Orientation.signs 28 0x71a6a175617575a3a65375a1a387a187a673a182a821a3976197a38781939873827321737563763297413270765398439143734170414031))).map Grid.toRows)
private def box27679_0_gram68_run0 : Option (Grid 12) := box27679_0_gram68_run0Rows.map Grid.ofRows
private theorem box27679_0_gram68_run0_eq : (box27679_0_gram66_right.bind (run row27679Orientation.signs 28 0x71a6a175617575a3a65375a1a387a187a673a182a821a3976197a38781939873827321737563763297413270765398439143734170414031)) = box27679_0_gram68_run0 := by decide +kernel

private theorem box27679_0_gram68_run : box27679_0_gram66_right.bind (run row27679Orientation.signs 28 0x71a6a175617575a3a65375a1a387a187a673a182a821a3976197a38781939873827321737563763297413270765398439143734170414031) = box27679_0_gram68_run0 :=
  box27679_0_gram68_run0_eq

def box27679_0_gram68 : Tree 12 := .close 28 0x71a6a175617575a3a65375a1a387a187a673a182a821a3976197a38781939873827321737563763297413270765398439143734170414031
private theorem box27679_0_gram68_checked : box27679_0_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram66_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram68_run (by decide +kernel)

def box27679_0_gram66 : Tree 12 := .split 5 0x70319840807373417041 3 4 (132673497817893) box27679_0_gram67 box27679_0_gram68
private theorem box27679_0_gram66_checked : box27679_0_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram62_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram66_run box27679_0_gram66_left_eq box27679_0_gram66_right_eq box27679_0_gram67_checked box27679_0_gram68_checked

def box27679_0_gram62 : Tree 12 := .split 4 0x9043b04154314031 1 7 (-90970239434695) box27679_0_gram63 box27679_0_gram66
private theorem box27679_0_gram62_checked : box27679_0_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram61_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram62_run box27679_0_gram62_left_eq box27679_0_gram62_right_eq box27679_0_gram63_checked box27679_0_gram66_checked

private def box27679_0_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram61_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_0_gram69_run0 : Option (Grid 12) := box27679_0_gram69_run0Rows.map Grid.ofRows
private theorem box27679_0_gram69_run0_eq : (box27679_0_gram61_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_0_gram69_run0 := by decide +kernel

private theorem box27679_0_gram69_run : box27679_0_gram61_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_0_gram69_run0 :=
  box27679_0_gram69_run0_eq

private def box27679_0_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram69_run0 0 0 1 7 (-90970239434695) false).map Grid.toRows)
private def box27679_0_gram69_left : Option (Grid 12) := box27679_0_gram69_leftRows.map Grid.ofRows
private theorem box27679_0_gram69_left_eq : splitChild? row27679Orientation.signs box27679_0_gram69_run0 0 0 1 7 (-90970239434695) false = box27679_0_gram69_left := by decide +kernel

private def box27679_0_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram69_run0 0 0 1 7 (-90970239434695) true).map Grid.toRows)
private def box27679_0_gram69_right : Option (Grid 12) := box27679_0_gram69_rightRows.map Grid.ofRows
private theorem box27679_0_gram69_right_eq : splitChild? row27679Orientation.signs box27679_0_gram69_run0 0 0 1 7 (-90970239434695) true = box27679_0_gram69_right := by decide +kernel

private def box27679_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram69_left.bind (run row27679Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27679_0_gram70_run0 : Option (Grid 12) := box27679_0_gram70_run0Rows.map Grid.ofRows
private theorem box27679_0_gram70_run0_eq : (box27679_0_gram69_left.bind (run row27679Orientation.signs 1 0x8271)) = box27679_0_gram70_run0 := by decide +kernel

private theorem box27679_0_gram70_run : box27679_0_gram69_left.bind (run row27679Orientation.signs 1 0x8271) = box27679_0_gram70_run0 :=
  box27679_0_gram70_run0_eq

private def box27679_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram70_run0 0 0 3 4 (153097446740051) false).map Grid.toRows)
private def box27679_0_gram70_left : Option (Grid 12) := box27679_0_gram70_leftRows.map Grid.ofRows
private theorem box27679_0_gram70_left_eq : splitChild? row27679Orientation.signs box27679_0_gram70_run0 0 0 3 4 (153097446740051) false = box27679_0_gram70_left := by decide +kernel

private def box27679_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram70_run0 0 0 3 4 (153097446740051) true).map Grid.toRows)
private def box27679_0_gram70_right : Option (Grid 12) := box27679_0_gram70_rightRows.map Grid.ofRows
private theorem box27679_0_gram70_right_eq : splitChild? row27679Orientation.signs box27679_0_gram70_run0 0 0 3 4 (153097446740051) true = box27679_0_gram70_right := by decide +kernel

private def box27679_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram70_left.bind (run row27679Orientation.signs 32 0xa17671a5a17575a3a65375baa387a187b584a132b781a821852185a7a897a3976197a387b1848193987382732173756352637632847154713270984097409140817380739043734170414031))).map Grid.toRows)
private def box27679_0_gram71_run0 : Option (Grid 12) := box27679_0_gram71_run0Rows.map Grid.ofRows
private theorem box27679_0_gram71_run0_eq : (box27679_0_gram70_left.bind (run row27679Orientation.signs 32 0xa17671a5a17575a3a65375baa387a187b584a132b781a821852185a7a897a3976197a387b1848193987382732173756352637632847154713270984097409140817380739043734170414031)) = box27679_0_gram71_run0 := by decide +kernel

private def box27679_0_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram71_run0.bind (run row27679Orientation.signs 6 0xa17671a5a17575a3a65375ba))).map Grid.toRows)
private def box27679_0_gram71_run32 : Option (Grid 12) := box27679_0_gram71_run32Rows.map Grid.ofRows
private theorem box27679_0_gram71_run32_eq : (box27679_0_gram71_run0.bind (run row27679Orientation.signs 6 0xa17671a5a17575a3a65375ba)) = box27679_0_gram71_run32 := by decide +kernel

private theorem box27679_0_gram71_run : box27679_0_gram70_left.bind (run row27679Orientation.signs 38 0xa17671a5a17575a3a65375baa387a187b584a132b781a821852185a7a897a3976197a387b1848193987382732173756352637632847154713270984097409140817380739043734170414031) = box27679_0_gram71_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa17671a5a17575a3a65375baa387a187b584a132b781a821852185a7a897a3976197a387b1848193987382732173756352637632847154713270984097409140817380739043734170414031 box27679_0_gram71_run0_eq (box27679_0_gram71_run32_eq)

def box27679_0_gram71 : Tree 12 := .close 38 0xa17671a5a17575a3a65375baa387a187b584a132b781a821852185a7a897a3976197a387b1848193987382732173756352637632847154713270984097409140817380739043734170414031
private theorem box27679_0_gram71_checked : box27679_0_gram71.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram70_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram71_run (by decide +kernel)

private def box27679_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram70_right.bind (run row27679Orientation.signs 25 0x73a5a365a673a321a387a165a673a132a821a3976197a3878273217375637632974132709740817391439043734170414031))).map Grid.toRows)
private def box27679_0_gram72_run0 : Option (Grid 12) := box27679_0_gram72_run0Rows.map Grid.ofRows
private theorem box27679_0_gram72_run0_eq : (box27679_0_gram70_right.bind (run row27679Orientation.signs 25 0x73a5a365a673a321a387a165a673a132a821a3976197a3878273217375637632974132709740817391439043734170414031)) = box27679_0_gram72_run0 := by decide +kernel

private theorem box27679_0_gram72_run : box27679_0_gram70_right.bind (run row27679Orientation.signs 25 0x73a5a365a673a321a387a165a673a132a821a3976197a3878273217375637632974132709740817391439043734170414031) = box27679_0_gram72_run0 :=
  box27679_0_gram72_run0_eq

def box27679_0_gram72 : Tree 12 := .close 25 0x73a5a365a673a321a387a165a673a132a821a3976197a3878273217375637632974132709740817391439043734170414031
private theorem box27679_0_gram72_checked : box27679_0_gram72.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram70_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram72_run (by decide +kernel)

def box27679_0_gram70 : Tree 12 := .split 1 0x8271 3 4 (153097446740051) box27679_0_gram71 box27679_0_gram72
private theorem box27679_0_gram70_checked : box27679_0_gram70.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram69_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram70_run box27679_0_gram70_left_eq box27679_0_gram70_right_eq box27679_0_gram71_checked box27679_0_gram72_checked

private theorem box27679_0_gram73_run : box27679_0_gram69_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram69_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram69_right

private def box27679_0_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram69_right 0 0 3 4 (153097446740051) false).map Grid.toRows)
private def box27679_0_gram73_left : Option (Grid 12) := box27679_0_gram73_leftRows.map Grid.ofRows
private theorem box27679_0_gram73_left_eq : splitChild? row27679Orientation.signs box27679_0_gram69_right 0 0 3 4 (153097446740051) false = box27679_0_gram73_left := by decide +kernel

private def box27679_0_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram69_right 0 0 3 4 (153097446740051) true).map Grid.toRows)
private def box27679_0_gram73_right : Option (Grid 12) := box27679_0_gram73_rightRows.map Grid.ofRows
private theorem box27679_0_gram73_right_eq : splitChild? row27679Orientation.signs box27679_0_gram69_right 0 0 3 4 (153097446740051) true = box27679_0_gram73_right := by decide +kernel

private def box27679_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram73_left.bind (run row27679Orientation.signs 30 0xa273a263a653a352a371a341a387a187a165a673a132a821a3976197a387a17582732173756352637632974132709740817391439043734170414031))).map Grid.toRows)
private def box27679_0_gram74_run0 : Option (Grid 12) := box27679_0_gram74_run0Rows.map Grid.ofRows
private theorem box27679_0_gram74_run0_eq : (box27679_0_gram73_left.bind (run row27679Orientation.signs 30 0xa273a263a653a352a371a341a387a187a165a673a132a821a3976197a387a17582732173756352637632974132709740817391439043734170414031)) = box27679_0_gram74_run0 := by decide +kernel

private theorem box27679_0_gram74_run : box27679_0_gram73_left.bind (run row27679Orientation.signs 30 0xa273a263a653a352a371a341a387a187a165a673a132a821a3976197a387a17582732173756352637632974132709740817391439043734170414031) = box27679_0_gram74_run0 :=
  box27679_0_gram74_run0_eq

def box27679_0_gram74 : Tree 12 := .close 30 0xa273a263a653a352a371a341a387a187a165a673a132a821a3976197a387a17582732173756352637632974132709740817391439043734170414031
private theorem box27679_0_gram74_checked : box27679_0_gram74.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram73_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram74_run (by decide +kernel)

private def box27679_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram73_right.bind (run row27679Orientation.signs 25 0xa673a653a352a321a387a16552a3a673a132a821a3976197a387a17582732173756352637632974132709143734170414031))).map Grid.toRows)
private def box27679_0_gram75_run0 : Option (Grid 12) := box27679_0_gram75_run0Rows.map Grid.ofRows
private theorem box27679_0_gram75_run0_eq : (box27679_0_gram73_right.bind (run row27679Orientation.signs 25 0xa673a653a352a321a387a16552a3a673a132a821a3976197a387a17582732173756352637632974132709143734170414031)) = box27679_0_gram75_run0 := by decide +kernel

private theorem box27679_0_gram75_run : box27679_0_gram73_right.bind (run row27679Orientation.signs 25 0xa673a653a352a321a387a16552a3a673a132a821a3976197a387a17582732173756352637632974132709143734170414031) = box27679_0_gram75_run0 :=
  box27679_0_gram75_run0_eq

def box27679_0_gram75 : Tree 12 := .close 25 0xa673a653a352a321a387a16552a3a673a132a821a3976197a387a17582732173756352637632974132709143734170414031
private theorem box27679_0_gram75_checked : box27679_0_gram75.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram73_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram75_run (by decide +kernel)

def box27679_0_gram73 : Tree 12 := .split 0 0x0 3 4 (153097446740051) box27679_0_gram74 box27679_0_gram75
private theorem box27679_0_gram73_checked : box27679_0_gram73.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram69_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram73_run box27679_0_gram73_left_eq box27679_0_gram73_right_eq box27679_0_gram74_checked box27679_0_gram75_checked

def box27679_0_gram69 : Tree 12 := .split 2 0x70317341 1 7 (-90970239434695) box27679_0_gram70 box27679_0_gram73
private theorem box27679_0_gram69_checked : box27679_0_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram61_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram69_run box27679_0_gram69_left_eq box27679_0_gram69_right_eq box27679_0_gram70_checked box27679_0_gram73_checked

def box27679_0_gram61 : Tree 12 := .split 0 0x0 3 4 (142885472278972) box27679_0_gram62 box27679_0_gram69
private theorem box27679_0_gram61_checked : box27679_0_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram60_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram61_run box27679_0_gram61_left_eq box27679_0_gram61_right_eq box27679_0_gram62_checked box27679_0_gram69_checked

private theorem box27679_0_gram76_run : box27679_0_gram60_right.bind (run row27679Orientation.signs 0 0x0) = box27679_0_gram60_right :=
  run_from_zero row27679Orientation.signs 0 box27679_0_gram60_right

private def box27679_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram60_right 0 0 3 4 (142885472278972) false).map Grid.toRows)
private def box27679_0_gram76_left : Option (Grid 12) := box27679_0_gram76_leftRows.map Grid.ofRows
private theorem box27679_0_gram76_left_eq : splitChild? row27679Orientation.signs box27679_0_gram60_right 0 0 3 4 (142885472278972) false = box27679_0_gram76_left := by decide +kernel

private def box27679_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram60_right 0 0 3 4 (142885472278972) true).map Grid.toRows)
private def box27679_0_gram76_right : Option (Grid 12) := box27679_0_gram76_rightRows.map Grid.ofRows
private theorem box27679_0_gram76_right_eq : splitChild? row27679Orientation.signs box27679_0_gram60_right 0 0 3 4 (142885472278972) true = box27679_0_gram76_right := by decide +kernel

private def box27679_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram76_left.bind (run row27679Orientation.signs 4 0x9143904380434031))).map Grid.toRows)
private def box27679_0_gram77_run0 : Option (Grid 12) := box27679_0_gram77_run0Rows.map Grid.ofRows
private theorem box27679_0_gram77_run0_eq : (box27679_0_gram76_left.bind (run row27679Orientation.signs 4 0x9143904380434031)) = box27679_0_gram77_run0 := by decide +kernel

private theorem box27679_0_gram77_run : box27679_0_gram76_left.bind (run row27679Orientation.signs 4 0x9143904380434031) = box27679_0_gram77_run0 :=
  box27679_0_gram77_run0_eq

private def box27679_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram77_run0 0 0 1 7 (-68867279045899) false).map Grid.toRows)
private def box27679_0_gram77_left : Option (Grid 12) := box27679_0_gram77_leftRows.map Grid.ofRows
private theorem box27679_0_gram77_left_eq : splitChild? row27679Orientation.signs box27679_0_gram77_run0 0 0 1 7 (-68867279045899) false = box27679_0_gram77_left := by decide +kernel

private def box27679_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram77_run0 0 0 1 7 (-68867279045899) true).map Grid.toRows)
private def box27679_0_gram77_right : Option (Grid 12) := box27679_0_gram77_rightRows.map Grid.ofRows
private theorem box27679_0_gram77_right_eq : splitChild? row27679Orientation.signs box27679_0_gram77_run0 0 0 1 7 (-68867279045899) true = box27679_0_gram77_right := by decide +kernel

private def box27679_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram77_left.bind (run row27679Orientation.signs 8 0xa387a897703198408073974173417041))).map Grid.toRows)
private def box27679_0_gram78_run0 : Option (Grid 12) := box27679_0_gram78_run0Rows.map Grid.ofRows
private theorem box27679_0_gram78_run0_eq : (box27679_0_gram77_left.bind (run row27679Orientation.signs 8 0xa387a897703198408073974173417041)) = box27679_0_gram78_run0 := by decide +kernel

private theorem box27679_0_gram78_run : box27679_0_gram77_left.bind (run row27679Orientation.signs 8 0xa387a897703198408073974173417041) = box27679_0_gram78_run0 :=
  box27679_0_gram78_run0_eq

private def box27679_0_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram78_run0 0 0 3 4 (132673497817893) false).map Grid.toRows)
private def box27679_0_gram78_left : Option (Grid 12) := box27679_0_gram78_leftRows.map Grid.ofRows
private theorem box27679_0_gram78_left_eq : splitChild? row27679Orientation.signs box27679_0_gram78_run0 0 0 3 4 (132673497817893) false = box27679_0_gram78_left := by decide +kernel

private def box27679_0_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram78_run0 0 0 3 4 (132673497817893) true).map Grid.toRows)
private def box27679_0_gram78_right : Option (Grid 12) := box27679_0_gram78_rightRows.map Grid.ofRows
private theorem box27679_0_gram78_right_eq : splitChild? row27679Orientation.signs box27679_0_gram78_run0 0 0 3 4 (132673497817893) true = box27679_0_gram78_right := by decide +kernel

private def box27679_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram78_left.bind (run row27679Orientation.signs 32 0x327532655384758352735263845375815481538185ba75ba81939843b781a871b57184713270a1b8a8b7b18481939843b543b7818471547185417031819375639843914375417341704154314031))).map Grid.toRows)
private def box27679_0_gram79_run0 : Option (Grid 12) := box27679_0_gram79_run0Rows.map Grid.ofRows
private theorem box27679_0_gram79_run0_eq : (box27679_0_gram78_left.bind (run row27679Orientation.signs 32 0x327532655384758352735263845375815481538185ba75ba81939843b781a871b57184713270a1b8a8b7b18481939843b543b7818471547185417031819375639843914375417341704154314031)) = box27679_0_gram79_run0 := by decide +kernel

private def box27679_0_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram79_run0.bind (run row27679Orientation.signs 7 0x3275326553847583527352638453))).map Grid.toRows)
private def box27679_0_gram79_run32 : Option (Grid 12) := box27679_0_gram79_run32Rows.map Grid.ofRows
private theorem box27679_0_gram79_run32_eq : (box27679_0_gram79_run0.bind (run row27679Orientation.signs 7 0x3275326553847583527352638453)) = box27679_0_gram79_run32 := by decide +kernel

private theorem box27679_0_gram79_run : box27679_0_gram78_left.bind (run row27679Orientation.signs 39 0x327532655384758352735263845375815481538185ba75ba81939843b781a871b57184713270a1b8a8b7b18481939843b543b7818471547185417031819375639843914375417341704154314031) = box27679_0_gram79_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0x327532655384758352735263845375815481538185ba75ba81939843b781a871b57184713270a1b8a8b7b18481939843b543b7818471547185417031819375639843914375417341704154314031 box27679_0_gram79_run0_eq (box27679_0_gram79_run32_eq)

def box27679_0_gram79 : Tree 12 := .close 39 0x327532655384758352735263845375815481538185ba75ba81939843b781a871b57184713270a1b8a8b7b18481939843b543b7818471547185417031819375639843914375417341704154314031
private theorem box27679_0_gram79_checked : box27679_0_gram79.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram78_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram79_run (by decide +kernel)

private def box27679_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram78_right.bind (run row27679Orientation.signs 32 0x71a6a176a17575a3a65375a1a387a187a182a832a3976197a387a17581939873827321737563763297413270a8409840a097a087a473807376539143734170414031))).map Grid.toRows)
private def box27679_0_gram80_run0 : Option (Grid 12) := box27679_0_gram80_run0Rows.map Grid.ofRows
private theorem box27679_0_gram80_run0_eq : (box27679_0_gram78_right.bind (run row27679Orientation.signs 32 0x71a6a176a17575a3a65375a1a387a187a182a832a3976197a387a17581939873827321737563763297413270a8409840a097a087a473807376539143734170414031)) = box27679_0_gram80_run0 := by decide +kernel

private def box27679_0_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram80_run0.bind (run row27679Orientation.signs 1 0x71a6))).map Grid.toRows)
private def box27679_0_gram80_run32 : Option (Grid 12) := box27679_0_gram80_run32Rows.map Grid.ofRows
private theorem box27679_0_gram80_run32_eq : (box27679_0_gram80_run0.bind (run row27679Orientation.signs 1 0x71a6)) = box27679_0_gram80_run32 := by decide +kernel

private theorem box27679_0_gram80_run : box27679_0_gram78_right.bind (run row27679Orientation.signs 33 0x71a6a176a17575a3a65375a1a387a187a182a832a3976197a387a17581939873827321737563763297413270a8409840a097a087a473807376539143734170414031) = box27679_0_gram80_run32 :=
  run_from_eq row27679Orientation.signs 32 1 0x71a6a176a17575a3a65375a1a387a187a182a832a3976197a387a17581939873827321737563763297413270a8409840a097a087a473807376539143734170414031 box27679_0_gram80_run0_eq (box27679_0_gram80_run32_eq)

def box27679_0_gram80 : Tree 12 := .close 33 0x71a6a176a17575a3a65375a1a387a187a182a832a3976197a387a17581939873827321737563763297413270a8409840a097a087a473807376539143734170414031
private theorem box27679_0_gram80_checked : box27679_0_gram80.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram78_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram80_run (by decide +kernel)

def box27679_0_gram78 : Tree 12 := .split 8 0xa387a897703198408073974173417041 3 4 (132673497817893) box27679_0_gram79 box27679_0_gram80
private theorem box27679_0_gram78_checked : box27679_0_gram78.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram77_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram78_run box27679_0_gram78_left_eq box27679_0_gram78_right_eq box27679_0_gram79_checked box27679_0_gram80_checked

private def box27679_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram77_right.bind (run row27679Orientation.signs 7 0xa897703198408073974173417041))).map Grid.toRows)
private def box27679_0_gram81_run0 : Option (Grid 12) := box27679_0_gram81_run0Rows.map Grid.ofRows
private theorem box27679_0_gram81_run0_eq : (box27679_0_gram77_right.bind (run row27679Orientation.signs 7 0xa897703198408073974173417041)) = box27679_0_gram81_run0 := by decide +kernel

private theorem box27679_0_gram81_run : box27679_0_gram77_right.bind (run row27679Orientation.signs 7 0xa897703198408073974173417041) = box27679_0_gram81_run0 :=
  box27679_0_gram81_run0_eq

private def box27679_0_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram81_run0 0 0 3 4 (132673497817893) false).map Grid.toRows)
private def box27679_0_gram81_left : Option (Grid 12) := box27679_0_gram81_leftRows.map Grid.ofRows
private theorem box27679_0_gram81_left_eq : splitChild? row27679Orientation.signs box27679_0_gram81_run0 0 0 3 4 (132673497817893) false = box27679_0_gram81_left := by decide +kernel

private def box27679_0_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram81_run0 0 0 3 4 (132673497817893) true).map Grid.toRows)
private def box27679_0_gram81_right : Option (Grid 12) := box27679_0_gram81_rightRows.map Grid.ofRows
private theorem box27679_0_gram81_right_eq : splitChild? row27679Orientation.signs box27679_0_gram81_run0 0 0 3 4 (132673497817893) true = box27679_0_gram81_right := by decide +kernel

private def box27679_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram81_left.bind (run row27679Orientation.signs 32 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b671867185baa8b76197a387a1877632b7818541863132707620a897a397819352639843b543604360725471974170313270984064937563914373417041643154314031))).map Grid.toRows)
private def box27679_0_gram82_run0 : Option (Grid 12) := box27679_0_gram82_run0Rows.map Grid.ofRows
private theorem box27679_0_gram82_run0_eq : (box27679_0_gram81_left.bind (run row27679Orientation.signs 32 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b671867185baa8b76197a387a1877632b7818541863132707620a897a397819352639843b543604360725471974170313270984064937563914373417041643154314031)) = box27679_0_gram82_run0 := by decide +kernel

private def box27679_0_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram82_run0.bind (run row27679Orientation.signs 20 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b6718671))).map Grid.toRows)
private def box27679_0_gram82_run32 : Option (Grid 12) := box27679_0_gram82_run32Rows.map Grid.ofRows
private theorem box27679_0_gram82_run32_eq : (box27679_0_gram82_run0.bind (run row27679Orientation.signs 20 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b6718671)) = box27679_0_gram82_run32 := by decide +kernel

private theorem box27679_0_gram82_run : box27679_0_gram81_left.bind (run row27679Orientation.signs 52 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b671867185baa8b76197a387a1877632b7818541863132707620a897a397819352639843b543604360725471974170313270984064937563914373417041643154314031) = box27679_0_gram82_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b671867185baa8b76197a387a1877632b7818541863132707620a897a397819352639843b543604360725471974170313270984064937563914373417041643154314031 box27679_0_gram82_run0_eq (box27679_0_gram82_run32_eq)

def box27679_0_gram82 : Tree 12 := .close 52 0x8562528186718571827182617621213085ba86b932a66175b58475a3a65375a15481a871b671867185baa8b76197a387a1877632b7818541863132707620a897a397819352639843b543604360725471974170313270984064937563914373417041643154314031
private theorem box27679_0_gram82_checked : box27679_0_gram82.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram81_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram82_run (by decide +kernel)

private def box27679_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram81_right.bind (run row27679Orientation.signs 31 0xa273a263a653a352a632a3715341a387a187a36552a3a673a8325471a397a387a175a8b4a473827375635263763297413270a38776539143734170414031))).map Grid.toRows)
private def box27679_0_gram83_run0 : Option (Grid 12) := box27679_0_gram83_run0Rows.map Grid.ofRows
private theorem box27679_0_gram83_run0_eq : (box27679_0_gram81_right.bind (run row27679Orientation.signs 31 0xa273a263a653a352a632a3715341a387a187a36552a3a673a8325471a397a387a175a8b4a473827375635263763297413270a38776539143734170414031)) = box27679_0_gram83_run0 := by decide +kernel

private theorem box27679_0_gram83_run : box27679_0_gram81_right.bind (run row27679Orientation.signs 31 0xa273a263a653a352a632a3715341a387a187a36552a3a673a8325471a397a387a175a8b4a473827375635263763297413270a38776539143734170414031) = box27679_0_gram83_run0 :=
  box27679_0_gram83_run0_eq

def box27679_0_gram83 : Tree 12 := .close 31 0xa273a263a653a352a632a3715341a387a187a36552a3a673a8325471a397a387a175a8b4a473827375635263763297413270a38776539143734170414031
private theorem box27679_0_gram83_checked : box27679_0_gram83.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram81_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram83_run (by decide +kernel)

def box27679_0_gram81 : Tree 12 := .split 7 0xa897703198408073974173417041 3 4 (132673497817893) box27679_0_gram82 box27679_0_gram83
private theorem box27679_0_gram81_checked : box27679_0_gram81.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram81_run box27679_0_gram81_left_eq box27679_0_gram81_right_eq box27679_0_gram82_checked box27679_0_gram83_checked

def box27679_0_gram77 : Tree 12 := .split 4 0x9143904380434031 1 7 (-68867279045899) box27679_0_gram78 box27679_0_gram81
private theorem box27679_0_gram77_checked : box27679_0_gram77.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram77_run box27679_0_gram77_left_eq box27679_0_gram77_right_eq box27679_0_gram78_checked box27679_0_gram81_checked

private def box27679_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram76_right.bind (run row27679Orientation.signs 6 0x7031b0839143804373414031))).map Grid.toRows)
private def box27679_0_gram84_run0 : Option (Grid 12) := box27679_0_gram84_run0Rows.map Grid.ofRows
private theorem box27679_0_gram84_run0_eq : (box27679_0_gram76_right.bind (run row27679Orientation.signs 6 0x7031b0839143804373414031)) = box27679_0_gram84_run0 := by decide +kernel

private theorem box27679_0_gram84_run : box27679_0_gram76_right.bind (run row27679Orientation.signs 6 0x7031b0839143804373414031) = box27679_0_gram84_run0 :=
  box27679_0_gram84_run0_eq

private def box27679_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram84_run0 0 0 1 7 (-68867279045899) false).map Grid.toRows)
private def box27679_0_gram84_left : Option (Grid 12) := box27679_0_gram84_leftRows.map Grid.ofRows
private theorem box27679_0_gram84_left_eq : splitChild? row27679Orientation.signs box27679_0_gram84_run0 0 0 1 7 (-68867279045899) false = box27679_0_gram84_left := by decide +kernel

private def box27679_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram84_run0 0 0 1 7 (-68867279045899) true).map Grid.toRows)
private def box27679_0_gram84_right : Option (Grid 12) := box27679_0_gram84_rightRows.map Grid.ofRows
private theorem box27679_0_gram84_right_eq : splitChild? row27679Orientation.signs box27679_0_gram84_run0 0 0 1 7 (-68867279045899) true = box27679_0_gram84_right := by decide +kernel

private def box27679_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram84_left.bind (run row27679Orientation.signs 4 0x3270765373417041))).map Grid.toRows)
private def box27679_0_gram85_run0 : Option (Grid 12) := box27679_0_gram85_run0Rows.map Grid.ofRows
private theorem box27679_0_gram85_run0_eq : (box27679_0_gram84_left.bind (run row27679Orientation.signs 4 0x3270765373417041)) = box27679_0_gram85_run0 := by decide +kernel

private theorem box27679_0_gram85_run : box27679_0_gram84_left.bind (run row27679Orientation.signs 4 0x3270765373417041) = box27679_0_gram85_run0 :=
  box27679_0_gram85_run0_eq

private def box27679_0_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram85_run0 0 0 3 4 (153097446740051) false).map Grid.toRows)
private def box27679_0_gram85_left : Option (Grid 12) := box27679_0_gram85_leftRows.map Grid.ofRows
private theorem box27679_0_gram85_left_eq : splitChild? row27679Orientation.signs box27679_0_gram85_run0 0 0 3 4 (153097446740051) false = box27679_0_gram85_left := by decide +kernel

private def box27679_0_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram85_run0 0 0 3 4 (153097446740051) true).map Grid.toRows)
private def box27679_0_gram85_right : Option (Grid 12) := box27679_0_gram85_rightRows.map Grid.ofRows
private theorem box27679_0_gram85_right_eq : splitChild? row27679Orientation.signs box27679_0_gram85_run0 0 0 3 4 (153097446740051) true = box27679_0_gram85_right := by decide +kernel

private def box27679_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram85_left.bind (run row27679Orientation.signs 27 0x7541543153a7a387a365a67375635341a821a397a387a175827321737563763254719741327091407563914390437632734170414031))).map Grid.toRows)
private def box27679_0_gram86_run0 : Option (Grid 12) := box27679_0_gram86_run0Rows.map Grid.ofRows
private theorem box27679_0_gram86_run0_eq : (box27679_0_gram85_left.bind (run row27679Orientation.signs 27 0x7541543153a7a387a365a67375635341a821a397a387a175827321737563763254719741327091407563914390437632734170414031)) = box27679_0_gram86_run0 := by decide +kernel

private theorem box27679_0_gram86_run : box27679_0_gram85_left.bind (run row27679Orientation.signs 27 0x7541543153a7a387a365a67375635341a821a397a387a175827321737563763254719741327091407563914390437632734170414031) = box27679_0_gram86_run0 :=
  box27679_0_gram86_run0_eq

def box27679_0_gram86 : Tree 12 := .close 27 0x7541543153a7a387a365a67375635341a821a397a387a175827321737563763254719741327091407563914390437632734170414031
private theorem box27679_0_gram86_checked : box27679_0_gram86.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram85_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram86_run (by decide +kernel)

private def box27679_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram85_right.bind (run row27679Orientation.signs 29 0xa763a653a352a371a3415341a387a1875263a132a4715471a821a397a387a175a8b4a4738273217375637632974132709140a387734170414031))).map Grid.toRows)
private def box27679_0_gram87_run0 : Option (Grid 12) := box27679_0_gram87_run0Rows.map Grid.ofRows
private theorem box27679_0_gram87_run0_eq : (box27679_0_gram85_right.bind (run row27679Orientation.signs 29 0xa763a653a352a371a3415341a387a1875263a132a4715471a821a397a387a175a8b4a4738273217375637632974132709140a387734170414031)) = box27679_0_gram87_run0 := by decide +kernel

private theorem box27679_0_gram87_run : box27679_0_gram85_right.bind (run row27679Orientation.signs 29 0xa763a653a352a371a3415341a387a1875263a132a4715471a821a397a387a175a8b4a4738273217375637632974132709140a387734170414031) = box27679_0_gram87_run0 :=
  box27679_0_gram87_run0_eq

def box27679_0_gram87 : Tree 12 := .close 29 0xa763a653a352a371a3415341a387a1875263a132a4715471a821a397a387a175a8b4a4738273217375637632974132709140a387734170414031
private theorem box27679_0_gram87_checked : box27679_0_gram87.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram85_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram87_run (by decide +kernel)

def box27679_0_gram85 : Tree 12 := .split 4 0x3270765373417041 3 4 (153097446740051) box27679_0_gram86 box27679_0_gram87
private theorem box27679_0_gram85_checked : box27679_0_gram85.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram84_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram85_run box27679_0_gram85_left_eq box27679_0_gram85_right_eq box27679_0_gram86_checked box27679_0_gram87_checked

private def box27679_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram84_right.bind (run row27679Orientation.signs 27 0x534154717563534154717563534154717563534154717563534154712130a8b775637632b7813270b740a397b0847653974173417041))).map Grid.toRows)
private def box27679_0_gram88_run0 : Option (Grid 12) := box27679_0_gram88_run0Rows.map Grid.ofRows
private theorem box27679_0_gram88_run0_eq : (box27679_0_gram84_right.bind (run row27679Orientation.signs 27 0x534154717563534154717563534154717563534154717563534154712130a8b775637632b7813270b740a397b0847653974173417041)) = box27679_0_gram88_run0 := by decide +kernel

private theorem box27679_0_gram88_run : box27679_0_gram84_right.bind (run row27679Orientation.signs 27 0x534154717563534154717563534154717563534154717563534154712130a8b775637632b7813270b740a397b0847653974173417041) = box27679_0_gram88_run0 :=
  box27679_0_gram88_run0_eq

private def box27679_0_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram88_run0 0 0 3 4 (153097446740051) false).map Grid.toRows)
private def box27679_0_gram88_left : Option (Grid 12) := box27679_0_gram88_leftRows.map Grid.ofRows
private theorem box27679_0_gram88_left_eq : splitChild? row27679Orientation.signs box27679_0_gram88_run0 0 0 3 4 (153097446740051) false = box27679_0_gram88_left := by decide +kernel

private def box27679_0_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_0_gram88_run0 0 0 3 4 (153097446740051) true).map Grid.toRows)
private def box27679_0_gram88_right : Option (Grid 12) := box27679_0_gram88_rightRows.map Grid.ofRows
private theorem box27679_0_gram88_right_eq : splitChild? row27679Orientation.signs box27679_0_gram88_run0 0 0 3 4 (153097446740051) true = box27679_0_gram88_right := by decide +kernel

private def box27679_0_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram88_left.bind (run row27679Orientation.signs 11 0x32a5a3655263a653a6323270a397a387734170414031))).map Grid.toRows)
private def box27679_0_gram89_run0 : Option (Grid 12) := box27679_0_gram89_run0Rows.map Grid.ofRows
private theorem box27679_0_gram89_run0_eq : (box27679_0_gram88_left.bind (run row27679Orientation.signs 11 0x32a5a3655263a653a6323270a397a387734170414031)) = box27679_0_gram89_run0 := by decide +kernel

private theorem box27679_0_gram89_run : box27679_0_gram88_left.bind (run row27679Orientation.signs 11 0x32a5a3655263a653a6323270a397a387734170414031) = box27679_0_gram89_run0 :=
  box27679_0_gram89_run0_eq

def box27679_0_gram89 : Tree 12 := .close 11 0x32a5a3655263a653a6323270a397a387734170414031
private theorem box27679_0_gram89_checked : box27679_0_gram89.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram88_left = true :=
  Tree.checkToFrom_close_eq box27679_0_gram89_run (by decide +kernel)

private def box27679_0_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_0_gram88_right.bind (run row27679Orientation.signs 23 0xa273a25353a2a3525341a397a38752a3526354719741a8213270a387a17582732173756391437632734170414031))).map Grid.toRows)
private def box27679_0_gram90_run0 : Option (Grid 12) := box27679_0_gram90_run0Rows.map Grid.ofRows
private theorem box27679_0_gram90_run0_eq : (box27679_0_gram88_right.bind (run row27679Orientation.signs 23 0xa273a25353a2a3525341a397a38752a3526354719741a8213270a387a17582732173756391437632734170414031)) = box27679_0_gram90_run0 := by decide +kernel

private theorem box27679_0_gram90_run : box27679_0_gram88_right.bind (run row27679Orientation.signs 23 0xa273a25353a2a3525341a397a38752a3526354719741a8213270a387a17582732173756391437632734170414031) = box27679_0_gram90_run0 :=
  box27679_0_gram90_run0_eq

def box27679_0_gram90 : Tree 12 := .close 23 0xa273a25353a2a3525341a397a38752a3526354719741a8213270a387a17582732173756391437632734170414031
private theorem box27679_0_gram90_checked : box27679_0_gram90.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram88_right = true :=
  Tree.checkToFrom_close_eq box27679_0_gram90_run (by decide +kernel)

def box27679_0_gram88 : Tree 12 := .split 27 0x534154717563534154717563534154717563534154717563534154712130a8b775637632b7813270b740a397b0847653974173417041 3 4 (153097446740051) box27679_0_gram89 box27679_0_gram90
private theorem box27679_0_gram88_checked : box27679_0_gram88.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram84_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram88_run box27679_0_gram88_left_eq box27679_0_gram88_right_eq box27679_0_gram89_checked box27679_0_gram90_checked

def box27679_0_gram84 : Tree 12 := .split 6 0x7031b0839143804373414031 1 7 (-68867279045899) box27679_0_gram85 box27679_0_gram88
private theorem box27679_0_gram84_checked : box27679_0_gram84.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram76_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram84_run box27679_0_gram84_left_eq box27679_0_gram84_right_eq box27679_0_gram85_checked box27679_0_gram88_checked

def box27679_0_gram76 : Tree 12 := .split 0 0x0 3 4 (142885472278972) box27679_0_gram77 box27679_0_gram84
private theorem box27679_0_gram76_checked : box27679_0_gram76.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram60_right = true :=
  Tree.checkToFrom_split_eq box27679_0_gram76_run box27679_0_gram76_left_eq box27679_0_gram76_right_eq box27679_0_gram77_checked box27679_0_gram84_checked

def box27679_0_gram60 : Tree 12 := .split 3 0xb184b1939143 1 7 (-79918759240297) box27679_0_gram61 box27679_0_gram76
theorem box27679_0_gram60_checked : box27679_0_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_0_gram59_left = true :=
  Tree.checkToFrom_split_eq box27679_0_gram60_run box27679_0_gram60_left_eq box27679_0_gram60_right_eq box27679_0_gram61_checked box27679_0_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
