module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box07.Bounds

/-! # Gram checks for row 36647 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram15_right.bind (run row36647Orientation.signs 7 0x425121a661949154615221a69564))).map Grid.toRows)
private def box36647_7_gram31_run0 : Option (Grid 11) := box36647_7_gram31_run0Rows.map Grid.ofRows
private theorem box36647_7_gram31_run0_eq : (box36647_7_gram15_right.bind (run row36647Orientation.signs 7 0x425121a661949154615221a69564)) = box36647_7_gram31_run0 := by decide +kernel

private theorem box36647_7_gram31_run : box36647_7_gram15_right.bind (run row36647Orientation.signs 7 0x425121a661949154615221a69564) = box36647_7_gram31_run0 :=
  box36647_7_gram31_run0_eq

private def box36647_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram31_run0 0 0 4 6 (-172313925735363) false).map Grid.toRows)
private def box36647_7_gram31_left : Option (Grid 11) := box36647_7_gram31_leftRows.map Grid.ofRows
private theorem box36647_7_gram31_left_eq : splitChild? row36647Orientation.signs box36647_7_gram31_run0 0 0 4 6 (-172313925735363) false = box36647_7_gram31_left := by decide +kernel

private def box36647_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram31_run0 0 0 4 6 (-172313925735363) true).map Grid.toRows)
private def box36647_7_gram31_right : Option (Grid 11) := box36647_7_gram31_rightRows.map Grid.ofRows
private theorem box36647_7_gram31_right_eq : splitChild? row36647Orientation.signs box36647_7_gram31_run0 0 0 4 6 (-172313925735363) true = box36647_7_gram31_right := by decide +kernel

private def box36647_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram31_left.bind (run row36647Orientation.signs 8 0xa45242a6a45242a6a45242a6a4968694))).map Grid.toRows)
private def box36647_7_gram32_run0 : Option (Grid 11) := box36647_7_gram32_run0Rows.map Grid.ofRows
private theorem box36647_7_gram32_run0_eq : (box36647_7_gram31_left.bind (run row36647Orientation.signs 8 0xa45242a6a45242a6a45242a6a4968694)) = box36647_7_gram32_run0 := by decide +kernel

private theorem box36647_7_gram32_run : box36647_7_gram31_left.bind (run row36647Orientation.signs 8 0xa45242a6a45242a6a45242a6a4968694) = box36647_7_gram32_run0 :=
  box36647_7_gram32_run0_eq

private def box36647_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram32_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram32_left : Option (Grid 11) := box36647_7_gram32_leftRows.map Grid.ofRows
private theorem box36647_7_gram32_left_eq : splitChild? row36647Orientation.signs box36647_7_gram32_run0 0 0 5 6 (70943010843551) false = box36647_7_gram32_left := by decide +kernel

private def box36647_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram32_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram32_right : Option (Grid 11) := box36647_7_gram32_rightRows.map Grid.ofRows
private theorem box36647_7_gram32_right_eq : splitChild? row36647Orientation.signs box36647_7_gram32_run0 0 0 5 6 (70943010843551) true = box36647_7_gram32_right := by decide +kernel

private def box36647_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram32_left.bind (run row36647Orientation.signs 4 0x216586a46194a465))).map Grid.toRows)
private def box36647_7_gram33_run0 : Option (Grid 11) := box36647_7_gram33_run0Rows.map Grid.ofRows
private theorem box36647_7_gram33_run0_eq : (box36647_7_gram32_left.bind (run row36647Orientation.signs 4 0x216586a46194a465)) = box36647_7_gram33_run0 := by decide +kernel

private theorem box36647_7_gram33_run : box36647_7_gram32_left.bind (run row36647Orientation.signs 4 0x216586a46194a465) = box36647_7_gram33_run0 :=
  box36647_7_gram33_run0_eq

private def box36647_7_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram33_run0 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram33_left : Option (Grid 11) := box36647_7_gram33_leftRows.map Grid.ofRows
private theorem box36647_7_gram33_left_eq : splitChild? row36647Orientation.signs box36647_7_gram33_run0 0 0 4 5 (32928917759122) false = box36647_7_gram33_left := by decide +kernel

private def box36647_7_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram33_run0 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram33_right : Option (Grid 11) := box36647_7_gram33_rightRows.map Grid.ofRows
private theorem box36647_7_gram33_right_eq : splitChild? row36647Orientation.signs box36647_7_gram33_run0 0 0 4 5 (32928917759122) true = box36647_7_gram33_right := by decide +kernel

private def box36647_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram33_left.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a6725474923120865492549154215485a674954265956485644251))).map Grid.toRows)
private def box36647_7_gram34_run0 : Option (Grid 11) := box36647_7_gram34_run0Rows.map Grid.ofRows
private theorem box36647_7_gram34_run0_eq : (box36647_7_gram33_left.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a6725474923120865492549154215485a674954265956485644251)) = box36647_7_gram34_run0 := by decide +kernel

private def box36647_7_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram34_run0.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a672547492312086549254))).map Grid.toRows)
private def box36647_7_gram34_run8 : Option (Grid 11) := box36647_7_gram34_run8Rows.map Grid.ofRows
private theorem box36647_7_gram34_run8_eq : (box36647_7_gram34_run0.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a672547492312086549254)) = box36647_7_gram34_run8 := by decide +kernel

private def box36647_7_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram34_run8.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a686547254749272547492))).map Grid.toRows)
private def box36647_7_gram34_run16 : Option (Grid 11) := box36647_7_gram34_run16Rows.map Grid.ofRows
private theorem box36647_7_gram34_run16_eq : (box36647_7_gram34_run8.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a686547254749285a686547254749272547492)) = box36647_7_gram34_run16 := by decide +kernel

private def box36647_7_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram34_run16.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a68654))).map Grid.toRows)
private def box36647_7_gram34_run24 : Option (Grid 11) := box36647_7_gram34_run24Rows.map Grid.ofRows
private theorem box36647_7_gram34_run24_eq : (box36647_7_gram34_run16.bind (run row36647Orientation.signs 8 0x85a686547254749285a686547254749285a68654)) = box36647_7_gram34_run24 := by decide +kernel

private def box36647_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram34_run24.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_7_gram34_run32 : Option (Grid 11) := box36647_7_gram34_run32Rows.map Grid.ofRows
private theorem box36647_7_gram34_run32_eq : (box36647_7_gram34_run24.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_7_gram34_run32 := by decide +kernel

private theorem box36647_7_gram34_run : box36647_7_gram33_left.bind (run row36647Orientation.signs 34 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a6725474923120865492549154215485a674954265956485644251) = box36647_7_gram34_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a6725474923120865492549154215485a674954265956485644251 box36647_7_gram34_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a672547492312086549254 box36647_7_gram34_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x85a686547254749285a686547254749285a686547254749285a686547254749272547492 box36647_7_gram34_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x85a686547254749285a686547254749285a68654 box36647_7_gram34_run24_eq (box36647_7_gram34_run32_eq))))

private def box36647_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram34_run32 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram34_left : Option (Grid 11) := box36647_7_gram34_leftRows.map Grid.ofRows
private theorem box36647_7_gram34_left_eq : splitChild? row36647Orientation.signs box36647_7_gram34_run32 0 0 4 6 (-184985290096839) false = box36647_7_gram34_left := by decide +kernel

private def box36647_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram34_run32 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram34_right : Option (Grid 11) := box36647_7_gram34_rightRows.map Grid.ofRows
private theorem box36647_7_gram34_right_eq : splitChild? row36647Orientation.signs box36647_7_gram34_run32 0 0 4 6 (-184985290096839) true = box36647_7_gram34_right := by decide +kernel

private def box36647_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram34_left.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120321085a681a642652165869461949564))).map Grid.toRows)
private def box36647_7_gram35_run0 : Option (Grid 11) := box36647_7_gram35_run0Rows.map Grid.ofRows
private theorem box36647_7_gram35_run0_eq : (box36647_7_gram34_left.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120321085a681a642652165869461949564)) = box36647_7_gram35_run0 := by decide +kernel

private def box36647_7_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram35_run0.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120))).map Grid.toRows)
private def box36647_7_gram35_run8 : Option (Grid 11) := box36647_7_gram35_run8Rows.map Grid.ofRows
private theorem box36647_7_gram35_run8_eq : (box36647_7_gram35_run0.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120)) = box36647_7_gram35_run8 := by decide +kernel

private def box36647_7_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram35_run8.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a68265))).map Grid.toRows)
private def box36647_7_gram35_run16 : Option (Grid 11) := box36647_7_gram35_run16Rows.map Grid.ofRows
private theorem box36647_7_gram35_run16_eq : (box36647_7_gram35_run8.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a68265)) = box36647_7_gram35_run16 := by decide +kernel

private def box36647_7_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram35_run16.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792))).map Grid.toRows)
private def box36647_7_gram35_run24 : Option (Grid 11) := box36647_7_gram35_run24Rows.map Grid.ofRows
private theorem box36647_7_gram35_run24_eq : (box36647_7_gram35_run16.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a692869184957498648654815482738792)) = box36647_7_gram35_run24 := by decide +kernel

private def box36647_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram35_run24.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a6))).map Grid.toRows)
private def box36647_7_gram35_run32 : Option (Grid 11) := box36647_7_gram35_run32Rows.map Grid.ofRows
private theorem box36647_7_gram35_run32_eq : (box36647_7_gram35_run24.bind (run row36647Orientation.signs 8 0x935153419531312032985397329782a6)) = box36647_7_gram35_run32 := by decide +kernel

private theorem box36647_7_gram35_run : box36647_7_gram34_left.bind (run row36647Orientation.signs 40 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120321085a681a642652165869461949564) = box36647_7_gram35_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120321085a681a642652165869461949564 box36647_7_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120 box36647_7_gram35_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a68265 box36647_7_gram35_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x935153419531312032985397329782a692869184957498648654815482738792 box36647_7_gram35_run24_eq (box36647_7_gram35_run32_eq))))

def box36647_7_gram35 : Tree 11 := .close 40 0x935153419531312032985397329782a692869184957498648654815482738792749293829372321043a885a682a6826598648564865492547254915474923120321085a681a642652165869461949564
private theorem box36647_7_gram35_checked : box36647_7_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram35_run (by decide +kernel)

private def box36647_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram34_right.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a67496426521657694619495648564865476547492))).map Grid.toRows)
private def box36647_7_gram36_run0 : Option (Grid 11) := box36647_7_gram36_run0Rows.map Grid.ofRows
private theorem box36647_7_gram36_run0_eq : (box36647_7_gram34_right.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a67496426521657694619495648564865476547492)) = box36647_7_gram36_run0 := by decide +kernel

private def box36647_7_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram36_run0.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a674964265))).map Grid.toRows)
private def box36647_7_gram36_run8 : Option (Grid 11) := box36647_7_gram36_run8Rows.map Grid.ofRows
private theorem box36647_7_gram36_run8_eq : (box36647_7_gram36_run0.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a674964265)) = box36647_7_gram36_run8 := by decide +kernel

private def box36647_7_gram36_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram36_run8.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a6826598648654925472549154))).map Grid.toRows)
private def box36647_7_gram36_run16 : Option (Grid 11) := box36647_7_gram36_run16Rows.map Grid.ofRows
private theorem box36647_7_gram36_run16_eq : (box36647_7_gram36_run8.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a6826598648654925472549154)) = box36647_7_gram36_run16 := by decide +kernel

private def box36647_7_gram36_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram36_run16.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a69864865472547154708382738792749280929372904131203210))).map Grid.toRows)
private def box36647_7_gram36_run24 : Option (Grid 11) := box36647_7_gram36_run24Rows.map Grid.ofRows
private theorem box36647_7_gram36_run24_eq : (box36647_7_gram36_run16.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a69864865472547154708382738792749280929372904131203210)) = box36647_7_gram36_run24 := by decide +kernel

private def box36647_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram36_run24.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a698648654725471547083))).map Grid.toRows)
private def box36647_7_gram36_run32 : Option (Grid 11) := box36647_7_gram36_run32Rows.map Grid.ofRows
private theorem box36647_7_gram36_run32_eq : (box36647_7_gram36_run24.bind (run row36647Orientation.signs 8 0x31723271712031203210329882a698648654725471547083)) = box36647_7_gram36_run32 := by decide +kernel

private def box36647_7_gram36_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram36_run32.bind (run row36647Orientation.signs 4 0x3172327171203120))).map Grid.toRows)
private def box36647_7_gram36_run40 : Option (Grid 11) := box36647_7_gram36_run40Rows.map Grid.ofRows
private theorem box36647_7_gram36_run40_eq : (box36647_7_gram36_run32.bind (run row36647Orientation.signs 4 0x3172327171203120)) = box36647_7_gram36_run40 := by decide +kernel

private theorem box36647_7_gram36_run : box36647_7_gram34_right.bind (run row36647Orientation.signs 44 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a67496426521657694619495648564865476547492) = box36647_7_gram36_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a67496426521657694619495648564865476547492 box36647_7_gram36_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a674964265 box36647_7_gram36_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a6826598648654925472549154 box36647_7_gram36_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x31723271712031203210329882a69864865472547154708382738792749280929372904131203210 box36647_7_gram36_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x31723271712031203210329882a698648654725471547083 box36647_7_gram36_run32_eq (box36647_7_gram36_run40_eq)))))

def box36647_7_gram36 : Tree 11 := .close 44 0x31723271712031203210329882a6986486547254715470838273879274928092937290413120321085a682a68265986486549254725491542154405150213120321085a67496426521657694619495648564865476547492
private theorem box36647_7_gram36_checked : box36647_7_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram36_run (by decide +kernel)

def box36647_7_gram34 : Tree 11 := .split 34 0x85a686547254749285a686547254749285a686547254749285a6865472547492725474923120321085a6725474923120865492549154215485a674954265956485644251 4 6 (-184985290096839) box36647_7_gram35 box36647_7_gram36
private theorem box36647_7_gram34_checked : box36647_7_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram33_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram34_run box36647_7_gram34_left_eq box36647_7_gram34_right_eq box36647_7_gram35_checked box36647_7_gram36_checked

private def box36647_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram33_right.bind (run row36647Orientation.signs 8 0x31203210312032109254215431207495426595644251))).map Grid.toRows)
private def box36647_7_gram37_run0 : Option (Grid 11) := box36647_7_gram37_run0Rows.map Grid.ofRows
private theorem box36647_7_gram37_run0_eq : (box36647_7_gram33_right.bind (run row36647Orientation.signs 8 0x31203210312032109254215431207495426595644251)) = box36647_7_gram37_run0 := by decide +kernel

private def box36647_7_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram37_run0.bind (run row36647Orientation.signs 3 0x312032103120))).map Grid.toRows)
private def box36647_7_gram37_run8 : Option (Grid 11) := box36647_7_gram37_run8Rows.map Grid.ofRows
private theorem box36647_7_gram37_run8_eq : (box36647_7_gram37_run0.bind (run row36647Orientation.signs 3 0x312032103120)) = box36647_7_gram37_run8 := by decide +kernel

private theorem box36647_7_gram37_run : box36647_7_gram33_right.bind (run row36647Orientation.signs 11 0x31203210312032109254215431207495426595644251) = box36647_7_gram37_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x31203210312032109254215431207495426595644251 box36647_7_gram37_run0_eq (box36647_7_gram37_run8_eq)

private def box36647_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram37_run8 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram37_left : Option (Grid 11) := box36647_7_gram37_leftRows.map Grid.ofRows
private theorem box36647_7_gram37_left_eq : splitChild? row36647Orientation.signs box36647_7_gram37_run8 0 0 4 6 (-184985290096839) false = box36647_7_gram37_left := by decide +kernel

private def box36647_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram37_run8 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram37_right : Option (Grid 11) := box36647_7_gram37_rightRows.map Grid.ofRows
private theorem box36647_7_gram37_right_eq : splitChild? row36647Orientation.signs box36647_7_gram37_run8 0 0 4 6 (-184985290096839) true = box36647_7_gram37_right := by decide +kernel

private def box36647_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram37_left.bind (run row36647Orientation.signs 8 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a68564865492547254749285a686949564725461547492))).map Grid.toRows)
private def box36647_7_gram38_run0 : Option (Grid 11) := box36647_7_gram38_run0Rows.map Grid.ofRows
private theorem box36647_7_gram38_run0_eq : (box36647_7_gram37_left.bind (run row36647Orientation.signs 8 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a68564865492547254749285a686949564725461547492)) = box36647_7_gram38_run0 := by decide +kernel

private def box36647_7_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram38_run0.bind (run row36647Orientation.signs 8 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a6856486549254))).map Grid.toRows)
private def box36647_7_gram38_run8 : Option (Grid 11) := box36647_7_gram38_run8Rows.map Grid.ofRows
private theorem box36647_7_gram38_run8_eq : (box36647_7_gram38_run0.bind (run row36647Orientation.signs 8 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a6856486549254)) = box36647_7_gram38_run8 := by decide +kernel

private def box36647_7_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram38_run8.bind (run row36647Orientation.signs 8 0x3210329882a6928632843184986486548154827393724372874285a682a68265))).map Grid.toRows)
private def box36647_7_gram38_run16 : Option (Grid 11) := box36647_7_gram38_run16Rows.map Grid.ofRows
private theorem box36647_7_gram38_run16_eq : (box36647_7_gram38_run8.bind (run row36647Orientation.signs 8 0x3210329882a6928632843184986486548154827393724372874285a682a68265)) = box36647_7_gram38_run16 := by decide +kernel

private def box36647_7_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram38_run16.bind (run row36647Orientation.signs 8 0x3210329882a692863284318498648654))).map Grid.toRows)
private def box36647_7_gram38_run24 : Option (Grid 11) := box36647_7_gram38_run24Rows.map Grid.ofRows
private theorem box36647_7_gram38_run24_eq : (box36647_7_gram38_run16.bind (run row36647Orientation.signs 8 0x3210329882a692863284318498648654)) = box36647_7_gram38_run24 := by decide +kernel

private theorem box36647_7_gram38_run : box36647_7_gram37_left.bind (run row36647Orientation.signs 32 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a68564865492547254749285a686949564725461547492) = box36647_7_gram38_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a68564865492547254749285a686949564725461547492 box36647_7_gram38_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a6856486549254 box36647_7_gram38_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x3210329882a6928632843184986486548154827393724372874285a682a68265 box36647_7_gram38_run16_eq (box36647_7_gram38_run24_eq)))

def box36647_7_gram38 : Tree 11 := .close 32 0x3210329882a6928632843184986486548154827393724372874285a682a6826586547254749285a681a68564865492547254749285a686949564725461547492
private theorem box36647_7_gram38_checked : box36647_7_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram38_run (by decide +kernel)

private def box36647_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram37_right.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a998647254749282a681a686a4a964925482547254a4654265956461547492))).map Grid.toRows)
private def box36647_7_gram39_run0 : Option (Grid 11) := box36647_7_gram39_run0Rows.map Grid.ofRows
private theorem box36647_7_gram39_run0_eq : (box36647_7_gram37_right.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a998647254749282a681a686a4a964925482547254a4654265956461547492)) = box36647_7_gram39_run0 := by decide +kernel

private def box36647_7_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram39_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a998647254749282a681a686a4a964))).map Grid.toRows)
private def box36647_7_gram39_run8 : Option (Grid 11) := box36647_7_gram39_run8Rows.map Grid.ofRows
private theorem box36647_7_gram39_run8_eq : (box36647_7_gram39_run0.bind (run row36647Orientation.signs 8 0x32103284318482734372874282a998647254749282a681a686a4a964)) = box36647_7_gram39_run8 := by decide +kernel

private def box36647_7_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram39_run8.bind (run row36647Orientation.signs 6 0x321032843184827343728742))).map Grid.toRows)
private def box36647_7_gram39_run16 : Option (Grid 11) := box36647_7_gram39_run16Rows.map Grid.ofRows
private theorem box36647_7_gram39_run16_eq : (box36647_7_gram39_run8.bind (run row36647Orientation.signs 6 0x321032843184827343728742)) = box36647_7_gram39_run16 := by decide +kernel

private theorem box36647_7_gram39_run : box36647_7_gram37_right.bind (run row36647Orientation.signs 22 0x32103284318482734372874282a998647254749282a681a686a4a964925482547254a4654265956461547492) = box36647_7_gram39_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x32103284318482734372874282a998647254749282a681a686a4a964925482547254a4654265956461547492 box36647_7_gram39_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x32103284318482734372874282a998647254749282a681a686a4a964 box36647_7_gram39_run8_eq (box36647_7_gram39_run16_eq))

def box36647_7_gram39 : Tree 11 := .close 22 0x32103284318482734372874282a998647254749282a681a686a4a964925482547254a4654265956461547492
private theorem box36647_7_gram39_checked : box36647_7_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram39_run (by decide +kernel)

def box36647_7_gram37 : Tree 11 := .split 11 0x31203210312032109254215431207495426595644251 4 6 (-184985290096839) box36647_7_gram38 box36647_7_gram39
private theorem box36647_7_gram37_checked : box36647_7_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram33_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram37_run box36647_7_gram37_left_eq box36647_7_gram37_right_eq box36647_7_gram38_checked box36647_7_gram39_checked

def box36647_7_gram33 : Tree 11 := .split 4 0x216586a46194a465 4 5 (32928917759122) box36647_7_gram34 box36647_7_gram37
private theorem box36647_7_gram33_checked : box36647_7_gram33.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram32_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram33_run box36647_7_gram33_left_eq box36647_7_gram33_right_eq box36647_7_gram34_checked box36647_7_gram37_checked

private def box36647_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram32_right.bind (run row36647Orientation.signs 4 0x86a4a465a2652165))).map Grid.toRows)
private def box36647_7_gram40_run0 : Option (Grid 11) := box36647_7_gram40_run0Rows.map Grid.ofRows
private theorem box36647_7_gram40_run0_eq : (box36647_7_gram32_right.bind (run row36647Orientation.signs 4 0x86a4a465a2652165)) = box36647_7_gram40_run0 := by decide +kernel

private theorem box36647_7_gram40_run : box36647_7_gram32_right.bind (run row36647Orientation.signs 4 0x86a4a465a2652165) = box36647_7_gram40_run0 :=
  box36647_7_gram40_run0_eq

private def box36647_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram40_run0 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram40_left : Option (Grid 11) := box36647_7_gram40_leftRows.map Grid.ofRows
private theorem box36647_7_gram40_left_eq : splitChild? row36647Orientation.signs box36647_7_gram40_run0 0 0 4 5 (32928917759122) false = box36647_7_gram40_left := by decide +kernel

private def box36647_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram40_run0 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram40_right : Option (Grid 11) := box36647_7_gram40_rightRows.map Grid.ofRows
private theorem box36647_7_gram40_right_eq : splitChild? row36647Orientation.signs box36647_7_gram40_run0 0 0 4 5 (32928917759122) true = box36647_7_gram40_right := by decide +kernel

private def box36647_7_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram40_left.bind (run row36647Orientation.signs 8 0x321085a686543120321085a686543120321085a68654405150213120321085a68194865491542154312085a64265956421544251))).map Grid.toRows)
private def box36647_7_gram41_run0 : Option (Grid 11) := box36647_7_gram41_run0Rows.map Grid.ofRows
private theorem box36647_7_gram41_run0_eq : (box36647_7_gram40_left.bind (run row36647Orientation.signs 8 0x321085a686543120321085a686543120321085a68654405150213120321085a68194865491542154312085a64265956421544251)) = box36647_7_gram41_run0 := by decide +kernel

private def box36647_7_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram41_run0.bind (run row36647Orientation.signs 8 0x321085a686543120321085a686543120321085a68654405150213120321085a681948654))).map Grid.toRows)
private def box36647_7_gram41_run8 : Option (Grid 11) := box36647_7_gram41_run8Rows.map Grid.ofRows
private theorem box36647_7_gram41_run8_eq : (box36647_7_gram41_run0.bind (run row36647Orientation.signs 8 0x321085a686543120321085a686543120321085a68654405150213120321085a681948654)) = box36647_7_gram41_run8 := by decide +kernel

private def box36647_7_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram41_run8.bind (run row36647Orientation.signs 8 0x321085a686543120321085a686543120321085a6))).map Grid.toRows)
private def box36647_7_gram41_run16 : Option (Grid 11) := box36647_7_gram41_run16Rows.map Grid.ofRows
private theorem box36647_7_gram41_run16_eq : (box36647_7_gram41_run8.bind (run row36647Orientation.signs 8 0x321085a686543120321085a686543120321085a6)) = box36647_7_gram41_run16 := by decide +kernel

private def box36647_7_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram41_run16.bind (run row36647Orientation.signs 2 0x321085a6))).map Grid.toRows)
private def box36647_7_gram41_run24 : Option (Grid 11) := box36647_7_gram41_run24Rows.map Grid.ofRows
private theorem box36647_7_gram41_run24_eq : (box36647_7_gram41_run16.bind (run row36647Orientation.signs 2 0x321085a6)) = box36647_7_gram41_run24 := by decide +kernel

private theorem box36647_7_gram41_run : box36647_7_gram40_left.bind (run row36647Orientation.signs 26 0x321085a686543120321085a686543120321085a68654405150213120321085a68194865491542154312085a64265956421544251) = box36647_7_gram41_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x321085a686543120321085a686543120321085a68654405150213120321085a68194865491542154312085a64265956421544251 box36647_7_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x321085a686543120321085a686543120321085a68654405150213120321085a681948654 box36647_7_gram41_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x321085a686543120321085a686543120321085a6 box36647_7_gram41_run16_eq (box36647_7_gram41_run24_eq)))

private def box36647_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram41_run24 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram41_left : Option (Grid 11) := box36647_7_gram41_leftRows.map Grid.ofRows
private theorem box36647_7_gram41_left_eq : splitChild? row36647Orientation.signs box36647_7_gram41_run24 0 0 5 6 (83614375205027) false = box36647_7_gram41_left := by decide +kernel

private def box36647_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram41_run24 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram41_right : Option (Grid 11) := box36647_7_gram41_rightRows.map Grid.ofRows
private theorem box36647_7_gram41_right_eq : splitChild? row36647Orientation.signs box36647_7_gram41_run24 0 0 5 6 (83614375205027) true = box36647_7_gram41_right := by decide +kernel

private def box36647_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram41_left.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a964986486544051502185a6a465a26542652165956486546154))).map Grid.toRows)
private def box36647_7_gram42_run0 : Option (Grid 11) := box36647_7_gram42_run0Rows.map Grid.ofRows
private theorem box36647_7_gram42_run0_eq : (box36647_7_gram41_left.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a964986486544051502185a6a465a26542652165956486546154)) = box36647_7_gram42_run0 := by decide +kernel

private def box36647_7_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram42_run0.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a9649864865440515021))).map Grid.toRows)
private def box36647_7_gram42_run8 : Option (Grid 11) := box36647_7_gram42_run8Rows.map Grid.ofRows
private theorem box36647_7_gram42_run8_eq : (box36647_7_gram42_run0.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a9649864865440515021)) = box36647_7_gram42_run8 := by decide +kernel

private def box36647_7_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram42_run8.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254715470838792749293829842804192a6))).map Grid.toRows)
private def box36647_7_gram42_run16 : Option (Grid 11) := box36647_7_gram42_run16Rows.map Grid.ofRows
private theorem box36647_7_gram42_run16_eq : (box36647_7_gram42_run8.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254715470838792749293829842804192a6)) = box36647_7_gram42_run16 := by decide +kernel

private def box36647_7_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram42_run16.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254))).map Grid.toRows)
private def box36647_7_gram42_run24 : Option (Grid 11) := box36647_7_gram42_run24Rows.map Grid.ofRows
private theorem box36647_7_gram42_run24_eq : (box36647_7_gram42_run16.bind (run row36647Orientation.signs 8 0x8742873232713251823071203120539732977254)) = box36647_7_gram42_run24 := by decide +kernel

private def box36647_7_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram42_run24.bind (run row36647Orientation.signs 2 0x87428732))).map Grid.toRows)
private def box36647_7_gram42_run32 : Option (Grid 11) := box36647_7_gram42_run32Rows.map Grid.ofRows
private theorem box36647_7_gram42_run32_eq : (box36647_7_gram42_run24.bind (run row36647Orientation.signs 2 0x87428732)) = box36647_7_gram42_run32 := by decide +kernel

private theorem box36647_7_gram42_run : box36647_7_gram41_left.bind (run row36647Orientation.signs 34 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a964986486544051502185a6a465a26542652165956486546154) = box36647_7_gram42_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a964986486544051502185a6a465a26542652165956486546154 box36647_7_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a9649864865440515021 box36647_7_gram42_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x8742873232713251823071203120539732977254715470838792749293829842804192a6 box36647_7_gram42_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x8742873232713251823071203120539732977254 box36647_7_gram42_run24_eq (box36647_7_gram42_run32_eq))))

def box36647_7_gram42 : Tree 11 := .close 34 0x8742873232713251823071203120539732977254715470838792749293829842804192a682a68165a984a964986486544051502185a6a465a26542652165956486546154
private theorem box36647_7_gram42_checked : box36647_7_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram41_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram42_run (by decide +kernel)

private def box36647_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram41_right.bind (run row36647Orientation.signs 8 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6a465a2654265a1652165865461546152))).map Grid.toRows)
private def box36647_7_gram43_run0 : Option (Grid 11) := box36647_7_gram43_run0Rows.map Grid.ofRows
private theorem box36647_7_gram43_run0_eq : (box36647_7_gram41_right.bind (run row36647Orientation.signs 8 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6a465a2654265a1652165865461546152)) = box36647_7_gram43_run0 := by decide +kernel

private def box36647_7_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram43_run0.bind (run row36647Orientation.signs 8 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6))).map Grid.toRows)
private def box36647_7_gram43_run8 : Option (Grid 11) := box36647_7_gram43_run8Rows.map Grid.ofRows
private theorem box36647_7_gram43_run8_eq : (box36647_7_gram43_run0.bind (run row36647Orientation.signs 8 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6)) = box36647_7_gram43_run8 := by decide +kernel

private def box36647_7_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram43_run8.bind (run row36647Orientation.signs 8 0x42a842757283827374928742821082a6865472548054749285a6))).map Grid.toRows)
private def box36647_7_gram43_run16 : Option (Grid 11) := box36647_7_gram43_run16Rows.map Grid.ofRows
private theorem box36647_7_gram43_run16_eq : (box36647_7_gram43_run8.bind (run row36647Orientation.signs 8 0x42a842757283827374928742821082a6865472548054749285a6)) = box36647_7_gram43_run16 := by decide +kernel

private def box36647_7_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram43_run16.bind (run row36647Orientation.signs 5 0x42a84275728382737492))).map Grid.toRows)
private def box36647_7_gram43_run24 : Option (Grid 11) := box36647_7_gram43_run24Rows.map Grid.ofRows
private theorem box36647_7_gram43_run24_eq : (box36647_7_gram43_run16.bind (run row36647Orientation.signs 5 0x42a84275728382737492)) = box36647_7_gram43_run24 := by decide +kernel

private theorem box36647_7_gram43_run : box36647_7_gram41_right.bind (run row36647Orientation.signs 29 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6a465a2654265a1652165865461546152) = box36647_7_gram43_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6a465a2654265a1652165865461546152 box36647_7_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6 box36647_7_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x42a842757283827374928742821082a6865472548054749285a6 box36647_7_gram43_run16_eq (box36647_7_gram43_run24_eq)))

def box36647_7_gram43 : Tree 11 := .close 29 0x42a842757283827374928742821082a6865472548054749285a692a6a984865440518041502185a681a6a465a2654265a1652165865461546152
private theorem box36647_7_gram43_checked : box36647_7_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram41_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram43_run (by decide +kernel)

def box36647_7_gram41 : Tree 11 := .split 26 0x321085a686543120321085a686543120321085a68654405150213120321085a68194865491542154312085a64265956421544251 5 6 (83614375205027) box36647_7_gram42 box36647_7_gram43
private theorem box36647_7_gram41_checked : box36647_7_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram41_run box36647_7_gram41_left_eq box36647_7_gram41_right_eq box36647_7_gram42_checked box36647_7_gram43_checked

private def box36647_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram40_right.bind (run row36647Orientation.signs 8 0x32103120915450212165956461544251))).map Grid.toRows)
private def box36647_7_gram44_run0 : Option (Grid 11) := box36647_7_gram44_run0Rows.map Grid.ofRows
private theorem box36647_7_gram44_run0_eq : (box36647_7_gram40_right.bind (run row36647Orientation.signs 8 0x32103120915450212165956461544251)) = box36647_7_gram44_run0 := by decide +kernel

private theorem box36647_7_gram44_run : box36647_7_gram40_right.bind (run row36647Orientation.signs 8 0x32103120915450212165956461544251) = box36647_7_gram44_run0 :=
  box36647_7_gram44_run0_eq

private def box36647_7_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram44_run0 0 0 5 6 (83614375205027) false).map Grid.toRows)
private def box36647_7_gram44_left : Option (Grid 11) := box36647_7_gram44_leftRows.map Grid.ofRows
private theorem box36647_7_gram44_left_eq : splitChild? row36647Orientation.signs box36647_7_gram44_run0 0 0 5 6 (83614375205027) false = box36647_7_gram44_left := by decide +kernel

private def box36647_7_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram44_run0 0 0 5 6 (83614375205027) true).map Grid.toRows)
private def box36647_7_gram44_right : Option (Grid 11) := box36647_7_gram44_rightRows.map Grid.ofRows
private theorem box36647_7_gram44_right_eq : splitChild? row36647Orientation.signs box36647_7_gram44_run0 0 0 5 6 (83614375205027) true = box36647_7_gram44_right := by decide +kernel

private def box36647_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram44_left.bind (run row36647Orientation.signs 8 0x6594957474517120725470837492874280417254749282a681a674959254954240515021a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_7_gram45_run0 : Option (Grid 11) := box36647_7_gram45_run0Rows.map Grid.ofRows
private theorem box36647_7_gram45_run0_eq : (box36647_7_gram44_left.bind (run row36647Orientation.signs 8 0x6594957474517120725470837492874280417254749282a681a674959254954240515021a2654265a1652165956461546152)) = box36647_7_gram45_run0 := by decide +kernel

private def box36647_7_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram45_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470837492874280417254749282a681a67495925495424051))).map Grid.toRows)
private def box36647_7_gram45_run8 : Option (Grid 11) := box36647_7_gram45_run8Rows.map Grid.ofRows
private theorem box36647_7_gram45_run8_eq : (box36647_7_gram45_run0.bind (run row36647Orientation.signs 8 0x6594957474517120725470837492874280417254749282a681a67495925495424051)) = box36647_7_gram45_run8 := by decide +kernel

private def box36647_7_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram45_run8.bind (run row36647Orientation.signs 8 0x659495747451712072547083749287428041))).map Grid.toRows)
private def box36647_7_gram45_run16 : Option (Grid 11) := box36647_7_gram45_run16Rows.map Grid.ofRows
private theorem box36647_7_gram45_run16_eq : (box36647_7_gram45_run8.bind (run row36647Orientation.signs 8 0x659495747451712072547083749287428041)) = box36647_7_gram45_run16 := by decide +kernel

private def box36647_7_gram45_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram45_run16.bind (run row36647Orientation.signs 1 0x6594))).map Grid.toRows)
private def box36647_7_gram45_run24 : Option (Grid 11) := box36647_7_gram45_run24Rows.map Grid.ofRows
private theorem box36647_7_gram45_run24_eq : (box36647_7_gram45_run16.bind (run row36647Orientation.signs 1 0x6594)) = box36647_7_gram45_run24 := by decide +kernel

private theorem box36647_7_gram45_run : box36647_7_gram44_left.bind (run row36647Orientation.signs 25 0x6594957474517120725470837492874280417254749282a681a674959254954240515021a2654265a1652165956461546152) = box36647_7_gram45_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x6594957474517120725470837492874280417254749282a681a674959254954240515021a2654265a1652165956461546152 box36647_7_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x6594957474517120725470837492874280417254749282a681a67495925495424051 box36647_7_gram45_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x659495747451712072547083749287428041 box36647_7_gram45_run16_eq (box36647_7_gram45_run24_eq)))

def box36647_7_gram45 : Tree 11 := .close 25 0x6594957474517120725470837492874280417254749282a681a674959254954240515021a2654265a1652165956461546152
private theorem box36647_7_gram45_checked : box36647_7_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram44_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram45_run (by decide +kernel)

private def box36647_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram44_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654502185a681a621a6a2654265a16561546152a052))).map Grid.toRows)
private def box36647_7_gram46_run0 : Option (Grid 11) := box36647_7_gram46_run0Rows.map Grid.ofRows
private theorem box36647_7_gram46_run0_eq : (box36647_7_gram44_right.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654502185a681a621a6a2654265a16561546152a052)) = box36647_7_gram46_run0 := by decide +kernel

private def box36647_7_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram46_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654502185a6))).map Grid.toRows)
private def box36647_7_gram46_run8 : Option (Grid 11) := box36647_7_gram46_run8Rows.map Grid.ofRows
private theorem box36647_7_gram46_run8_eq : (box36647_7_gram46_run0.bind (run row36647Orientation.signs 8 0x85a6865485a68654405185a68654502185a6)) = box36647_7_gram46_run8 := by decide +kernel

private def box36647_7_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram46_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_7_gram46_run16 : Option (Grid 11) := box36647_7_gram46_run16Rows.map Grid.ofRows
private theorem box36647_7_gram46_run16_eq : (box36647_7_gram46_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_7_gram46_run16 := by decide +kernel

private theorem box36647_7_gram46_run : box36647_7_gram44_right.bind (run row36647Orientation.signs 17 0x85a6865485a68654405185a68654502185a681a621a6a2654265a16561546152a052) = box36647_7_gram46_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a6865485a68654405185a68654502185a681a621a6a2654265a16561546152a052 box36647_7_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a6865485a68654405185a68654502185a6 box36647_7_gram46_run8_eq (box36647_7_gram46_run16_eq))

private def box36647_7_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram46_run16 0 0 4 6 (-184985290096839) false).map Grid.toRows)
private def box36647_7_gram46_left : Option (Grid 11) := box36647_7_gram46_leftRows.map Grid.ofRows
private theorem box36647_7_gram46_left_eq : splitChild? row36647Orientation.signs box36647_7_gram46_run16 0 0 4 6 (-184985290096839) false = box36647_7_gram46_left := by decide +kernel

private def box36647_7_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram46_run16 0 0 4 6 (-184985290096839) true).map Grid.toRows)
private def box36647_7_gram46_right : Option (Grid 11) := box36647_7_gram46_rightRows.map Grid.ofRows
private theorem box36647_7_gram46_right_eq : splitChild? row36647Orientation.signs box36647_7_gram46_run16 0 0 4 6 (-184985290096839) true = box36647_7_gram46_right := by decide +kernel

private def box36647_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram46_left.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495a16586949184a9649564865481546154))).map Grid.toRows)
private def box36647_7_gram47_run0 : Option (Grid 11) := box36647_7_gram47_run0Rows.map Grid.ofRows
private theorem box36647_7_gram47_run0_eq : (box36647_7_gram46_left.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495a16586949184a9649564865481546154)) = box36647_7_gram47_run0 := by decide +kernel

private def box36647_7_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram47_run0.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495))).map Grid.toRows)
private def box36647_7_gram47_run8 : Option (Grid 11) := box36647_7_gram47_run8Rows.map Grid.ofRows
private theorem box36647_7_gram47_run8_eq : (box36647_7_gram47_run0.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495)) = box36647_7_gram47_run8 := by decide +kernel

private def box36647_7_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram47_run8.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a19041))).map Grid.toRows)
private def box36647_7_gram47_run16 : Option (Grid 11) := box36647_7_gram47_run16Rows.map Grid.ofRows
private theorem box36647_7_gram47_run16_eq : (box36647_7_gram47_run8.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a19041)) = box36647_7_gram47_run16 := by decide +kernel

private def box36647_7_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram47_run16.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a690858194986485648654))).map Grid.toRows)
private def box36647_7_gram47_run24 : Option (Grid 11) := box36647_7_gram47_run24Rows.map Grid.ofRows
private theorem box36647_7_gram47_run24_eq : (box36647_7_gram47_run16.bind (run row36647Orientation.signs 8 0x40737043749243824372407274517051405171208210509782a690858194986485648654)) = box36647_7_gram47_run24 := by decide +kernel

private def box36647_7_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram47_run24.bind (run row36647Orientation.signs 8 0x4073704374924382437240727451705140517120))).map Grid.toRows)
private def box36647_7_gram47_run32 : Option (Grid 11) := box36647_7_gram47_run32Rows.map Grid.ofRows
private theorem box36647_7_gram47_run32_eq : (box36647_7_gram47_run24.bind (run row36647Orientation.signs 8 0x4073704374924382437240727451705140517120)) = box36647_7_gram47_run32 := by decide +kernel

private def box36647_7_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram47_run32.bind (run row36647Orientation.signs 2 0x40737043))).map Grid.toRows)
private def box36647_7_gram47_run40 : Option (Grid 11) := box36647_7_gram47_run40Rows.map Grid.ofRows
private theorem box36647_7_gram47_run40_eq : (box36647_7_gram47_run32.bind (run row36647Orientation.signs 2 0x40737043)) = box36647_7_gram47_run40 := by decide +kernel

private theorem box36647_7_gram47_run : box36647_7_gram46_left.bind (run row36647Orientation.signs 42 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495a16586949184a9649564865481546154) = box36647_7_gram47_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495a16586949184a9649564865481546154 box36647_7_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495 box36647_7_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a19041 box36647_7_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x40737043749243824372407274517051405171208210509782a690858194986485648654 box36647_7_gram47_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x4073704374924382437240727451705140517120 box36647_7_gram47_run32_eq (box36647_7_gram47_run40_eq)))))

def box36647_7_gram47 : Tree 11 := .close 42 0x40737043749243824372407274517051405171208210509782a69085819498648564865492547254915471547083874290a190418041a021502185a682a681a621a67495a16586949184a9649564865481546154
private theorem box36647_7_gram47_checked : box36647_7_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram46_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram47_run (by decide +kernel)

private def box36647_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram46_right.bind (run row36647Orientation.signs 8 0x10828021821082a681a621a6a265a1658065869481949864856491648654615454626452615260526541))).map Grid.toRows)
private def box36647_7_gram48_run0 : Option (Grid 11) := box36647_7_gram48_run0Rows.map Grid.ofRows
private theorem box36647_7_gram48_run0_eq : (box36647_7_gram46_right.bind (run row36647Orientation.signs 8 0x10828021821082a681a621a6a265a1658065869481949864856491648654615454626452615260526541)) = box36647_7_gram48_run0 := by decide +kernel

private def box36647_7_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram48_run0.bind (run row36647Orientation.signs 8 0x10828021821082a681a621a6a265a16580658694819498648564))).map Grid.toRows)
private def box36647_7_gram48_run8 : Option (Grid 11) := box36647_7_gram48_run8Rows.map Grid.ofRows
private theorem box36647_7_gram48_run8_eq : (box36647_7_gram48_run0.bind (run row36647Orientation.signs 8 0x10828021821082a681a621a6a265a16580658694819498648564)) = box36647_7_gram48_run8 := by decide +kernel

private def box36647_7_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram48_run8.bind (run row36647Orientation.signs 5 0x10828021821082a681a6))).map Grid.toRows)
private def box36647_7_gram48_run16 : Option (Grid 11) := box36647_7_gram48_run16Rows.map Grid.ofRows
private theorem box36647_7_gram48_run16_eq : (box36647_7_gram48_run8.bind (run row36647Orientation.signs 5 0x10828021821082a681a6)) = box36647_7_gram48_run16 := by decide +kernel

private theorem box36647_7_gram48_run : box36647_7_gram46_right.bind (run row36647Orientation.signs 21 0x10828021821082a681a621a6a265a1658065869481949864856491648654615454626452615260526541) = box36647_7_gram48_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x10828021821082a681a621a6a265a1658065869481949864856491648654615454626452615260526541 box36647_7_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x10828021821082a681a621a6a265a16580658694819498648564 box36647_7_gram48_run8_eq (box36647_7_gram48_run16_eq))

def box36647_7_gram48 : Tree 11 := .close 21 0x10828021821082a681a621a6a265a1658065869481949864856491648654615454626452615260526541
private theorem box36647_7_gram48_checked : box36647_7_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram46_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram48_run (by decide +kernel)

def box36647_7_gram46 : Tree 11 := .split 17 0x85a6865485a68654405185a68654502185a681a621a6a2654265a16561546152a052 4 6 (-184985290096839) box36647_7_gram47 box36647_7_gram48
private theorem box36647_7_gram46_checked : box36647_7_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram46_run box36647_7_gram46_left_eq box36647_7_gram46_right_eq box36647_7_gram47_checked box36647_7_gram48_checked

def box36647_7_gram44 : Tree 11 := .split 8 0x32103120915450212165956461544251 5 6 (83614375205027) box36647_7_gram45 box36647_7_gram46
private theorem box36647_7_gram44_checked : box36647_7_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram44_run box36647_7_gram44_left_eq box36647_7_gram44_right_eq box36647_7_gram45_checked box36647_7_gram46_checked

def box36647_7_gram40 : Tree 11 := .split 4 0x86a4a465a2652165 4 5 (32928917759122) box36647_7_gram41 box36647_7_gram44
private theorem box36647_7_gram40_checked : box36647_7_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram40_run box36647_7_gram40_left_eq box36647_7_gram40_right_eq box36647_7_gram41_checked box36647_7_gram44_checked

def box36647_7_gram32 : Tree 11 := .split 8 0xa45242a6a45242a6a45242a6a4968694 5 6 (70943010843551) box36647_7_gram33 box36647_7_gram40
private theorem box36647_7_gram32_checked : box36647_7_gram32.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram32_run box36647_7_gram32_left_eq box36647_7_gram32_right_eq box36647_7_gram33_checked box36647_7_gram40_checked

private def box36647_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram31_right.bind (run row36647Orientation.signs 6 0x9154a45242a6619498649564))).map Grid.toRows)
private def box36647_7_gram49_run0 : Option (Grid 11) := box36647_7_gram49_run0Rows.map Grid.ofRows
private theorem box36647_7_gram49_run0_eq : (box36647_7_gram31_right.bind (run row36647Orientation.signs 6 0x9154a45242a6619498649564)) = box36647_7_gram49_run0 := by decide +kernel

private theorem box36647_7_gram49_run : box36647_7_gram31_right.bind (run row36647Orientation.signs 6 0x9154a45242a6619498649564) = box36647_7_gram49_run0 :=
  box36647_7_gram49_run0_eq

private def box36647_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram49_run0 0 0 5 6 (70943010843551) false).map Grid.toRows)
private def box36647_7_gram49_left : Option (Grid 11) := box36647_7_gram49_leftRows.map Grid.ofRows
private theorem box36647_7_gram49_left_eq : splitChild? row36647Orientation.signs box36647_7_gram49_run0 0 0 5 6 (70943010843551) false = box36647_7_gram49_left := by decide +kernel

private def box36647_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram49_run0 0 0 5 6 (70943010843551) true).map Grid.toRows)
private def box36647_7_gram49_right : Option (Grid 11) := box36647_7_gram49_rightRows.map Grid.ofRows
private theorem box36647_7_gram49_right_eq : splitChild? row36647Orientation.signs box36647_7_gram49_run0 0 0 5 6 (70943010843551) true = box36647_7_gram49_right := by decide +kernel

private def box36647_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram49_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465a2654265216581949564856491646152))).map Grid.toRows)
private def box36647_7_gram50_run0 : Option (Grid 11) := box36647_7_gram50_run0Rows.map Grid.ofRows
private theorem box36647_7_gram50_run0_eq : (box36647_7_gram49_left.bind (run row36647Orientation.signs 8 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465a2654265216581949564856491646152)) = box36647_7_gram50_run0 := by decide +kernel

private def box36647_7_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram50_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465))).map Grid.toRows)
private def box36647_7_gram50_run8 : Option (Grid 11) := box36647_7_gram50_run8Rows.map Grid.ofRows
private theorem box36647_7_gram50_run8_eq : (box36647_7_gram50_run0.bind (run row36647Orientation.signs 8 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465)) = box36647_7_gram50_run8 := by decide +kernel

private def box36647_7_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram50_run8.bind (run row36647Orientation.signs 8 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a1))).map Grid.toRows)
private def box36647_7_gram50_run16 : Option (Grid 11) := box36647_7_gram50_run16Rows.map Grid.ofRows
private theorem box36647_7_gram50_run16_eq : (box36647_7_gram50_run8.bind (run row36647Orientation.signs 8 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a1)) = box36647_7_gram50_run16 := by decide +kernel

private def box36647_7_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram50_run16.bind (run row36647Orientation.signs 8 0x72547492725474927254749232107254749272547492312032107254))).map Grid.toRows)
private def box36647_7_gram50_run24 : Option (Grid 11) := box36647_7_gram50_run24Rows.map Grid.ofRows
private theorem box36647_7_gram50_run24_eq : (box36647_7_gram50_run16.bind (run row36647Orientation.signs 8 0x72547492725474927254749232107254749272547492312032107254)) = box36647_7_gram50_run24 := by decide +kernel

private def box36647_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram50_run24.bind (run row36647Orientation.signs 6 0x725474927254749272547492))).map Grid.toRows)
private def box36647_7_gram50_run32 : Option (Grid 11) := box36647_7_gram50_run32Rows.map Grid.ofRows
private theorem box36647_7_gram50_run32_eq : (box36647_7_gram50_run24.bind (run row36647Orientation.signs 6 0x725474927254749272547492)) = box36647_7_gram50_run32 := by decide +kernel

private theorem box36647_7_gram50_run : box36647_7_gram49_left.bind (run row36647Orientation.signs 38 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465a2654265216581949564856491646152) = box36647_7_gram50_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465a2654265216581949564856491646152 box36647_7_gram50_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465 box36647_7_gram50_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a1 box36647_7_gram50_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x72547492725474927254749232107254749272547492312032107254 box36647_7_gram50_run24_eq (box36647_7_gram50_run32_eq))))

private def box36647_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram50_run32 0 0 4 5 (32928917759122) false).map Grid.toRows)
private def box36647_7_gram50_left : Option (Grid 11) := box36647_7_gram50_leftRows.map Grid.ofRows
private theorem box36647_7_gram50_left_eq : splitChild? row36647Orientation.signs box36647_7_gram50_run32 0 0 4 5 (32928917759122) false = box36647_7_gram50_left := by decide +kernel

private def box36647_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_7_gram50_run32 0 0 4 5 (32928917759122) true).map Grid.toRows)
private def box36647_7_gram50_right : Option (Grid 11) := box36647_7_gram50_rightRows.map Grid.ofRows
private theorem box36647_7_gram50_right_eq : splitChild? row36647Orientation.signs box36647_7_gram50_run32 0 0 4 5 (32928917759122) true = box36647_7_gram50_right := by decide +kernel

private def box36647_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram50_left.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a8925472547492a465426595649254725461544251))).map Grid.toRows)
private def box36647_7_gram51_run0 : Option (Grid 11) := box36647_7_gram51_run0Rows.map Grid.ofRows
private theorem box36647_7_gram51_run0_eq : (box36647_7_gram50_left.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a8925472547492a465426595649254725461544251)) = box36647_7_gram51_run0 := by decide +kernel

private def box36647_7_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram51_run0.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a892547254))).map Grid.toRows)
private def box36647_7_gram51_run8 : Option (Grid 11) := box36647_7_gram51_run8Rows.map Grid.ofRows
private theorem box36647_7_gram51_run8_eq : (box36647_7_gram51_run0.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a892547254)) = box36647_7_gram51_run8 := by decide +kernel

private def box36647_7_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram51_run8.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8))).map Grid.toRows)
private def box36647_7_gram51_run16 : Option (Grid 11) := box36647_7_gram51_run16Rows.map Grid.ofRows
private theorem box36647_7_gram51_run16_eq : (box36647_7_gram51_run8.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8)) = box36647_7_gram51_run16 := by decide +kernel

private def box36647_7_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram51_run16.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384))).map Grid.toRows)
private def box36647_7_gram51_run24 : Option (Grid 11) := box36647_7_gram51_run24Rows.map Grid.ofRows
private theorem box36647_7_gram51_run24_eq : (box36647_7_gram51_run16.bind (run row36647Orientation.signs 8 0x6173637276a163a1a371a7313120a765a384)) = box36647_7_gram51_run24 := by decide +kernel

private def box36647_7_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram51_run24.bind (run row36647Orientation.signs 1 0x6173))).map Grid.toRows)
private def box36647_7_gram51_run32 : Option (Grid 11) := box36647_7_gram51_run32Rows.map Grid.ofRows
private theorem box36647_7_gram51_run32_eq : (box36647_7_gram51_run24.bind (run row36647Orientation.signs 1 0x6173)) = box36647_7_gram51_run32 := by decide +kernel

private theorem box36647_7_gram51_run : box36647_7_gram50_left.bind (run row36647Orientation.signs 33 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a8925472547492a465426595649254725461544251) = box36647_7_gram51_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a8925472547492a465426595649254725461544251 box36647_7_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a892547254 box36647_7_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8 box36647_7_gram51_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x6173637276a163a1a371a7313120a765a384 box36647_7_gram51_run24_eq (box36647_7_gram51_run32_eq))))

def box36647_7_gram51 : Tree 11 := .close 33 0x6173637276a163a1a371a7313120a765a384327476547254749263724372a75143a8a384725471547492437243a8925472547492a465426595649254725461544251
private theorem box36647_7_gram51_checked : box36647_7_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box36647_7_gram51_run (by decide +kernel)

private def box36647_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram50_right.bind (run row36647Orientation.signs 8 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a9426521659254825472546154749242519541))).map Grid.toRows)
private def box36647_7_gram52_run0 : Option (Grid 11) := box36647_7_gram52_run0Rows.map Grid.ofRows
private theorem box36647_7_gram52_run0_eq : (box36647_7_gram50_right.bind (run row36647Orientation.signs 8 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a9426521659254825472546154749242519541)) = box36647_7_gram52_run0 := by decide +kernel

private def box36647_7_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram52_run0.bind (run row36647Orientation.signs 8 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a94265))).map Grid.toRows)
private def box36647_7_gram52_run8 : Option (Grid 11) := box36647_7_gram52_run8Rows.map Grid.ofRows
private theorem box36647_7_gram52_run8_eq : (box36647_7_gram52_run0.bind (run row36647Orientation.signs 8 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a94265)) = box36647_7_gram52_run8 := by decide +kernel

private def box36647_7_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram52_run8.bind (run row36647Orientation.signs 8 0x1075507471547054708380738792749280924052984240519041502182a9a964986492649254725421548273))).map Grid.toRows)
private def box36647_7_gram52_run16 : Option (Grid 11) := box36647_7_gram52_run16Rows.map Grid.ofRows
private theorem box36647_7_gram52_run16_eq : (box36647_7_gram52_run8.bind (run row36647Orientation.signs 8 0x1075507471547054708380738792749280924052984240519041502182a9a964986492649254725421548273)) = box36647_7_gram52_run16 := by decide +kernel

private def box36647_7_gram52_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram52_run16.bind (run row36647Orientation.signs 8 0x10755074715470547083807387927492809240529842405190415021))).map Grid.toRows)
private def box36647_7_gram52_run24 : Option (Grid 11) := box36647_7_gram52_run24Rows.map Grid.ofRows
private theorem box36647_7_gram52_run24_eq : (box36647_7_gram52_run16.bind (run row36647Orientation.signs 8 0x10755074715470547083807387927492809240529842405190415021)) = box36647_7_gram52_run24 := by decide +kernel

private def box36647_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram52_run24.bind (run row36647Orientation.signs 6 0x107550747154705470838073))).map Grid.toRows)
private def box36647_7_gram52_run32 : Option (Grid 11) := box36647_7_gram52_run32Rows.map Grid.ofRows
private theorem box36647_7_gram52_run32_eq : (box36647_7_gram52_run24.bind (run row36647Orientation.signs 6 0x107550747154705470838073)) = box36647_7_gram52_run32 := by decide +kernel

private theorem box36647_7_gram52_run : box36647_7_gram50_right.bind (run row36647Orientation.signs 38 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a9426521659254825472546154749242519541) = box36647_7_gram52_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a9426521659254825472546154749242519541 box36647_7_gram52_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a94265 box36647_7_gram52_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x1075507471547054708380738792749280924052984240519041502182a9a964986492649254725421548273 box36647_7_gram52_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x10755074715470547083807387927492809240529842405190415021 box36647_7_gram52_run24_eq (box36647_7_gram52_run32_eq))))

def box36647_7_gram52 : Tree 11 := .close 38 0x1075507471547054708380738792749280924052984240519041502182a9a9649864926492547254215482737492a452874286a14051502182a9426521659254825472546154749242519541
private theorem box36647_7_gram52_checked : box36647_7_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram52_run (by decide +kernel)

def box36647_7_gram50 : Tree 11 := .split 38 0x7254749272547492725474923210725474927254749231203210725474923120321082a698647254749286a131203210749586a4a96492543120a465a2654265216581949564856491646152 4 5 (32928917759122) box36647_7_gram51 box36647_7_gram52
private theorem box36647_7_gram50_checked : box36647_7_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box36647_7_gram50_run box36647_7_gram50_left_eq box36647_7_gram50_right_eq box36647_7_gram51_checked box36647_7_gram52_checked

private def box36647_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram49_right.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452645295413120a2654265216591646152))).map Grid.toRows)
private def box36647_7_gram53_run0 : Option (Grid 11) := box36647_7_gram53_run0Rows.map Grid.ofRows
private theorem box36647_7_gram53_run0_eq : (box36647_7_gram49_right.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452645295413120a2654265216591646152)) = box36647_7_gram53_run0 := by decide +kernel

private def box36647_7_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run0.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452))).map Grid.toRows)
private def box36647_7_gram53_run8 : Option (Grid 11) := box36647_7_gram53_run8Rows.map Grid.ofRows
private theorem box36647_7_gram53_run8_eq : (box36647_7_gram53_run0.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452)) = box36647_7_gram53_run8 := by decide +kernel

private def box36647_7_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run8.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a1954131203210))).map Grid.toRows)
private def box36647_7_gram53_run16 : Option (Grid 11) := box36647_7_gram53_run16Rows.map Grid.ofRows
private theorem box36647_7_gram53_run16_eq : (box36647_7_gram53_run8.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a1954131203210)) = box36647_7_gram53_run16 := by decide +kernel

private def box36647_7_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run16.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6))).map Grid.toRows)
private def box36647_7_gram53_run24 : Option (Grid 11) := box36647_7_gram53_run24Rows.map Grid.ofRows
private theorem box36647_7_gram53_run24_eq : (box36647_7_gram53_run16.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6)) = box36647_7_gram53_run24 := by decide +kernel

private def box36647_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run24.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120))).map Grid.toRows)
private def box36647_7_gram53_run32 : Option (Grid 11) := box36647_7_gram53_run32Rows.map Grid.ofRows
private theorem box36647_7_gram53_run32_eq : (box36647_7_gram53_run24.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120)) = box36647_7_gram53_run32 := by decide +kernel

private def box36647_7_gram53_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run32.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a3847254827374924372))).map Grid.toRows)
private def box36647_7_gram53_run40 : Option (Grid 11) := box36647_7_gram53_run40Rows.map Grid.ofRows
private theorem box36647_7_gram53_run40_eq : (box36647_7_gram53_run32.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a3847254827374924372)) = box36647_7_gram53_run40 := by decide +kernel

private def box36647_7_gram53_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run40.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a384725482737492))).map Grid.toRows)
private def box36647_7_gram53_run48 : Option (Grid 11) := box36647_7_gram53_run48Rows.map Grid.ofRows
private theorem box36647_7_gram53_run48_eq : (box36647_7_gram53_run40.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a384725482737492)) = box36647_7_gram53_run48 := by decide +kernel

private def box36647_7_gram53_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run48.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382))).map Grid.toRows)
private def box36647_7_gram53_run56 : Option (Grid 11) := box36647_7_gram53_run56Rows.map Grid.ofRows
private theorem box36647_7_gram53_run56_eq : (box36647_7_gram53_run48.bind (run row36647Orientation.signs 8 0x3210317553743274715474924382534282a992867254827374924382)) = box36647_7_gram53_run56 := by decide +kernel

private def box36647_7_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_7_gram53_run56.bind (run row36647Orientation.signs 6 0x321031755374327471547492))).map Grid.toRows)
private def box36647_7_gram53_run64 : Option (Grid 11) := box36647_7_gram53_run64Rows.map Grid.ofRows
private theorem box36647_7_gram53_run64_eq : (box36647_7_gram53_run56.bind (run row36647Orientation.signs 6 0x321031755374327471547492)) = box36647_7_gram53_run64 := by decide +kernel

private theorem box36647_7_gram53_run : box36647_7_gram49_right.bind (run row36647Orientation.signs 70 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452645295413120a2654265216591646152) = box36647_7_gram53_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452645295413120a2654265216591646152 box36647_7_gram53_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452 box36647_7_gram53_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a1954131203210 box36647_7_gram53_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6 box36647_7_gram53_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120 box36647_7_gram53_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a3847254827374924372 box36647_7_gram53_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a384725482737492 box36647_7_gram53_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x3210317553743274715474924382534282a992867254827374924382 box36647_7_gram53_run56_eq (box36647_7_gram53_run64_eq))))))))

def box36647_7_gram53 : Tree 11 := .close 70 0x3210317553743274715474924382534282a992867254827374924382874282a943a89286a3847254827374924372874243a8a38472548273749243728742321043a872548273749287423120321082547254749285613120321082a6986492547254749286a195413120321086a486948194a964916492546154a452645295413120a2654265216591646152
private theorem box36647_7_gram53_checked : box36647_7_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box36647_7_gram53_run (by decide +kernel)

def box36647_7_gram49 : Tree 11 := .split 6 0x9154a45242a6619498649564 5 6 (70943010843551) box36647_7_gram50 box36647_7_gram53
private theorem box36647_7_gram49_checked : box36647_7_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram49_run box36647_7_gram49_left_eq box36647_7_gram49_right_eq box36647_7_gram50_checked box36647_7_gram53_checked

def box36647_7_gram31 : Tree 11 := .split 7 0x425121a661949154615221a69564 4 6 (-172313925735363) box36647_7_gram32 box36647_7_gram49
theorem box36647_7_gram31_checked : box36647_7_gram31.checkToFrom row36647Orientation.signs (fun _ => false) box36647_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box36647_7_gram31_run box36647_7_gram31_left_eq box36647_7_gram31_right_eq box36647_7_gram32_checked box36647_7_gram49_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
