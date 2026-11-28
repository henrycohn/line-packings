module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box11.Bounds

/-! # Gram checks for row 36647 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_11_gram542_run : box36647_11_gram516_right.bind (run row36647Orientation.signs 0 0x0) = box36647_11_gram516_right :=
  run_from_zero row36647Orientation.signs 0 box36647_11_gram516_right

private def box36647_11_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram516_right 0 0 5 6 (124518222493661) false).map Grid.toRows)
private def box36647_11_gram542_left : Option (Grid 11) := box36647_11_gram542_leftRows.map Grid.ofRows
private theorem box36647_11_gram542_left_eq : splitChild? row36647Orientation.signs box36647_11_gram516_right 0 0 5 6 (124518222493661) false = box36647_11_gram542_left := by decide +kernel

private def box36647_11_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram516_right 0 0 5 6 (124518222493661) true).map Grid.toRows)
private def box36647_11_gram542_right : Option (Grid 11) := box36647_11_gram542_rightRows.map Grid.ofRows
private theorem box36647_11_gram542_right_eq : splitChild? row36647Orientation.signs box36647_11_gram516_right 0 0 5 6 (124518222493661) true = box36647_11_gram542_right := by decide +kernel

private def box36647_11_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram542_left.bind (run row36647Orientation.signs 4 0x615242a6a2659564))).map Grid.toRows)
private def box36647_11_gram543_run0 : Option (Grid 11) := box36647_11_gram543_run0Rows.map Grid.ofRows
private theorem box36647_11_gram543_run0_eq : (box36647_11_gram542_left.bind (run row36647Orientation.signs 4 0x615242a6a2659564)) = box36647_11_gram543_run0 := by decide +kernel

private theorem box36647_11_gram543_run : box36647_11_gram542_left.bind (run row36647Orientation.signs 4 0x615242a6a2659564) = box36647_11_gram543_run0 :=
  box36647_11_gram543_run0_eq

private def box36647_11_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram543_run0 0 0 4 5 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram543_left : Option (Grid 11) := box36647_11_gram543_leftRows.map Grid.ofRows
private theorem box36647_11_gram543_left_eq : splitChild? row36647Orientation.signs box36647_11_gram543_run0 0 0 4 5 (87089276379343) false = box36647_11_gram543_left := by decide +kernel

private def box36647_11_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram543_run0 0 0 4 5 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram543_right : Option (Grid 11) := box36647_11_gram543_rightRows.map Grid.ofRows
private theorem box36647_11_gram543_right_eq : splitChild? row36647Orientation.signs box36647_11_gram543_run0 0 0 4 5 (87089276379343) true = box36647_11_gram543_right := by decide +kernel

private def box36647_11_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram543_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154))).map Grid.toRows)
private def box36647_11_gram544_run0 : Option (Grid 11) := box36647_11_gram544_run0Rows.map Grid.ofRows
private theorem box36647_11_gram544_run0_eq : (box36647_11_gram543_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154)) = box36647_11_gram544_run0 := by decide +kernel

private theorem box36647_11_gram544_run : box36647_11_gram543_left.bind (run row36647Orientation.signs 6 0x6542425121a6426561949154) = box36647_11_gram544_run0 :=
  box36647_11_gram544_run0_eq

def box36647_11_gram544 : Tree 11 := .close 6 0x6542425121a6426561949154
private theorem box36647_11_gram544_checked : box36647_11_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram543_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram544_run (by decide +kernel)

private def box36647_11_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram543_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a66194a9649154615221a6619495649154))).map Grid.toRows)
private def box36647_11_gram545_run0 : Option (Grid 11) := box36647_11_gram545_run0Rows.map Grid.ofRows
private theorem box36647_11_gram545_run0_eq : (box36647_11_gram543_right.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a66194a9649154615221a6619495649154)) = box36647_11_gram545_run0 := by decide +kernel

private def box36647_11_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram545_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a6))).map Grid.toRows)
private def box36647_11_gram545_run8 : Option (Grid 11) := box36647_11_gram545_run8Rows.map Grid.ofRows
private theorem box36647_11_gram545_run8_eq : (box36647_11_gram545_run0.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a6)) = box36647_11_gram545_run8 := by decide +kernel

private def box36647_11_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram545_run8.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a4652165))).map Grid.toRows)
private def box36647_11_gram545_run16 : Option (Grid 11) := box36647_11_gram545_run16Rows.map Grid.ofRows
private theorem box36647_11_gram545_run16_eq : (box36647_11_gram545_run8.bind (run row36647Orientation.signs 8 0x61545462645261526542425142a6a4652165)) = box36647_11_gram545_run16 := by decide +kernel

private def box36647_11_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram545_run16.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_11_gram545_run24 : Option (Grid 11) := box36647_11_gram545_run24Rows.map Grid.ofRows
private theorem box36647_11_gram545_run24_eq : (box36647_11_gram545_run16.bind (run row36647Orientation.signs 1 0x6154)) = box36647_11_gram545_run24 := by decide +kernel

private theorem box36647_11_gram545_run : box36647_11_gram543_right.bind (run row36647Orientation.signs 25 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a66194a9649154615221a6619495649154) = box36647_11_gram545_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a66194a9649154615221a6619495649154 box36647_11_gram545_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a6 box36647_11_gram545_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x61545462645261526542425142a6a4652165 box36647_11_gram545_run16_eq (box36647_11_gram545_run24_eq)))

def box36647_11_gram545 : Tree 11 := .close 25 0x61545462645261526542425142a6a465216561949164a492a4526152a961425121a66194a9649154615221a6619495649154
private theorem box36647_11_gram545_checked : box36647_11_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram543_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram545_run (by decide +kernel)

def box36647_11_gram543 : Tree 11 := .split 4 0x615242a6a2659564 4 5 (87089276379343) box36647_11_gram544 box36647_11_gram545
private theorem box36647_11_gram543_checked : box36647_11_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram542_left = true :=
  Tree.checkToFrom_split_eq box36647_11_gram543_run box36647_11_gram543_left_eq box36647_11_gram543_right_eq box36647_11_gram544_checked box36647_11_gram545_checked

private def box36647_11_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram542_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564))).map Grid.toRows)
private def box36647_11_gram546_run0 : Option (Grid 11) := box36647_11_gram546_run0Rows.map Grid.ofRows
private theorem box36647_11_gram546_run0_eq : (box36647_11_gram542_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564)) = box36647_11_gram546_run0 := by decide +kernel

private theorem box36647_11_gram546_run : box36647_11_gram542_right.bind (run row36647Orientation.signs 5 0x615242a621a5a2659564) = box36647_11_gram546_run0 :=
  box36647_11_gram546_run0_eq

private def box36647_11_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram546_run0 0 0 4 5 (87089276379343) false).map Grid.toRows)
private def box36647_11_gram546_left : Option (Grid 11) := box36647_11_gram546_leftRows.map Grid.ofRows
private theorem box36647_11_gram546_left_eq : splitChild? row36647Orientation.signs box36647_11_gram546_run0 0 0 4 5 (87089276379343) false = box36647_11_gram546_left := by decide +kernel

private def box36647_11_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_11_gram546_run0 0 0 4 5 (87089276379343) true).map Grid.toRows)
private def box36647_11_gram546_right : Option (Grid 11) := box36647_11_gram546_rightRows.map Grid.ofRows
private theorem box36647_11_gram546_right_eq : splitChild? row36647Orientation.signs box36647_11_gram546_run0 0 0 4 5 (87089276379343) true = box36647_11_gram546_right := by decide +kernel

private def box36647_11_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram546_left.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a45295644251))).map Grid.toRows)
private def box36647_11_gram547_run0 : Option (Grid 11) := box36647_11_gram547_run0Rows.map Grid.ofRows
private theorem box36647_11_gram547_run0_eq : (box36647_11_gram546_left.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a45295644251)) = box36647_11_gram547_run0 := by decide +kernel

private def box36647_11_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram547_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a94296))).map Grid.toRows)
private def box36647_11_gram547_run8 : Option (Grid 11) := box36647_11_gram547_run8Rows.map Grid.ofRows
private theorem box36647_11_gram547_run8_eq : (box36647_11_gram547_run0.bind (run row36647Orientation.signs 8 0x42969264429692a4a462a452425121a94296)) = box36647_11_gram547_run8 := by decide +kernel

private def box36647_11_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram547_run8.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_11_gram547_run16 : Option (Grid 11) := box36647_11_gram547_run16Rows.map Grid.ofRows
private theorem box36647_11_gram547_run16_eq : (box36647_11_gram547_run8.bind (run row36647Orientation.signs 1 0x4296)) = box36647_11_gram547_run16 := by decide +kernel

private theorem box36647_11_gram547_run : box36647_11_gram546_left.bind (run row36647Orientation.signs 17 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a45295644251) = box36647_11_gram547_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a45295644251 box36647_11_gram547_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x42969264429692a4a462a452425121a94296 box36647_11_gram547_run8_eq (box36647_11_gram547_run16_eq))

def box36647_11_gram547 : Tree 11 := .close 17 0x42969264429692a4a462a452425121a9429692a1a9616194a9649154a45295644251
private theorem box36647_11_gram547_checked : box36647_11_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram546_left = true :=
  Tree.checkToFrom_close_eq box36647_11_gram547_run (by decide +kernel)

private def box36647_11_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram546_right.bind (run row36647Orientation.signs 8 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a9616194a9649864956486549154a4524251))).map Grid.toRows)
private def box36647_11_gram548_run0 : Option (Grid 11) := box36647_11_gram548_run0Rows.map Grid.ofRows
private theorem box36647_11_gram548_run0_eq : (box36647_11_gram546_right.bind (run row36647Orientation.signs 8 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a9616194a9649864956486549154a4524251)) = box36647_11_gram548_run0 := by decide +kernel

private def box36647_11_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram548_run0.bind (run row36647Orientation.signs 8 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a961))).map Grid.toRows)
private def box36647_11_gram548_run8 : Option (Grid 11) := box36647_11_gram548_run8Rows.map Grid.ofRows
private theorem box36647_11_gram548_run8_eq : (box36647_11_gram548_run0.bind (run row36647Orientation.signs 8 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a961)) = box36647_11_gram548_run8 := by decide +kernel

private def box36647_11_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_11_gram548_run8.bind (run row36647Orientation.signs 8 0x4296926492549562954292a1a9614296))).map Grid.toRows)
private def box36647_11_gram548_run16 : Option (Grid 11) := box36647_11_gram548_run16Rows.map Grid.ofRows
private theorem box36647_11_gram548_run16_eq : (box36647_11_gram548_run8.bind (run row36647Orientation.signs 8 0x4296926492549562954292a1a9614296)) = box36647_11_gram548_run16 := by decide +kernel

private theorem box36647_11_gram548_run : box36647_11_gram546_right.bind (run row36647Orientation.signs 24 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a9616194a9649864956486549154a4524251) = box36647_11_gram548_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a9616194a9649864956486549154a4524251 box36647_11_gram548_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a961 box36647_11_gram548_run8_eq (box36647_11_gram548_run16_eq))

def box36647_11_gram548 : Tree 11 := .close 24 0x4296926492549562954292a1a9614296618492a1a961425181a921a99154a9616194a9649864956486549154a4524251
private theorem box36647_11_gram548_checked : box36647_11_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram546_right = true :=
  Tree.checkToFrom_close_eq box36647_11_gram548_run (by decide +kernel)

def box36647_11_gram546 : Tree 11 := .split 5 0x615242a621a5a2659564 4 5 (87089276379343) box36647_11_gram547 box36647_11_gram548
private theorem box36647_11_gram546_checked : box36647_11_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram542_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram546_run box36647_11_gram546_left_eq box36647_11_gram546_right_eq box36647_11_gram547_checked box36647_11_gram548_checked

def box36647_11_gram542 : Tree 11 := .split 0 0x0 5 6 (124518222493661) box36647_11_gram543 box36647_11_gram546
theorem box36647_11_gram542_checked : box36647_11_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_11_gram516_right = true :=
  Tree.checkToFrom_split_eq box36647_11_gram542_run box36647_11_gram542_left_eq box36647_11_gram542_right_eq box36647_11_gram543_checked box36647_11_gram546_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
