module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box07.Bounds

/-! # Gram checks for row 11986 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_7_gram8_run : box11986_7_gram0_right.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram0_right :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram0_right

private def box11986_7_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram0_right 0 0 0 5 (103982835689612) false).map Grid.toRows)
private def box11986_7_gram8_left : Option (Grid 12) := box11986_7_gram8_leftRows.map Grid.ofRows
private theorem box11986_7_gram8_left_eq : splitChild? row11986Orientation.signs box11986_7_gram0_right 0 0 0 5 (103982835689612) false = box11986_7_gram8_left := by decide +kernel

private def box11986_7_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram0_right 0 0 0 5 (103982835689612) true).map Grid.toRows)
private def box11986_7_gram8_right : Option (Grid 12) := box11986_7_gram8_rightRows.map Grid.ofRows
private theorem box11986_7_gram8_right_eq : splitChild? row11986Orientation.signs box11986_7_gram0_right 0 0 0 5 (103982835689612) true = box11986_7_gram8_right := by decide +kernel

private theorem box11986_7_gram9_run : box11986_7_gram8_left.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram8_left :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram8_left

private def box11986_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram8_left 0 0 0 10 (133040072333992) false).map Grid.toRows)
private def box11986_7_gram9_left : Option (Grid 12) := box11986_7_gram9_leftRows.map Grid.ofRows
private theorem box11986_7_gram9_left_eq : splitChild? row11986Orientation.signs box11986_7_gram8_left 0 0 0 10 (133040072333992) false = box11986_7_gram9_left := by decide +kernel

private def box11986_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram8_left 0 0 0 10 (133040072333992) true).map Grid.toRows)
private def box11986_7_gram9_right : Option (Grid 12) := box11986_7_gram9_rightRows.map Grid.ofRows
private theorem box11986_7_gram9_right_eq : splitChild? row11986Orientation.signs box11986_7_gram8_left 0 0 0 10 (133040072333992) true = box11986_7_gram9_right := by decide +kernel

private theorem box11986_7_gram10_run : box11986_7_gram9_left.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram9_left :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram9_left

private def box11986_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram9_left 0 0 0 5 (62564718581196) false).map Grid.toRows)
private def box11986_7_gram10_left : Option (Grid 12) := box11986_7_gram10_leftRows.map Grid.ofRows
private theorem box11986_7_gram10_left_eq : splitChild? row11986Orientation.signs box11986_7_gram9_left 0 0 0 5 (62564718581196) false = box11986_7_gram10_left := by decide +kernel

private def box11986_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram9_left 0 0 0 5 (62564718581196) true).map Grid.toRows)
private def box11986_7_gram10_right : Option (Grid 12) := box11986_7_gram10_rightRows.map Grid.ofRows
private theorem box11986_7_gram10_right_eq : splitChild? row11986Orientation.signs box11986_7_gram9_left 0 0 0 5 (62564718581196) true = box11986_7_gram10_right := by decide +kernel

private def box11986_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram10_left.bind (run row11986Orientation.signs 3 0x312021505130))).map Grid.toRows)
private def box11986_7_gram11_run0 : Option (Grid 12) := box11986_7_gram11_run0Rows.map Grid.ofRows
private theorem box11986_7_gram11_run0_eq : (box11986_7_gram10_left.bind (run row11986Orientation.signs 3 0x312021505130)) = box11986_7_gram11_run0 := by decide +kernel

private theorem box11986_7_gram11_run : box11986_7_gram10_left.bind (run row11986Orientation.signs 3 0x312021505130) = box11986_7_gram11_run0 :=
  box11986_7_gram11_run0_eq

def box11986_7_gram11 : Tree 12 := .close 3 0x312021505130
private theorem box11986_7_gram11_checked : box11986_7_gram11.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram11_run (by decide +kernel)

private def box11986_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram10_right.bind (run row11986Orientation.signs 32 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172403154a0435021304310b0a8403154a043504310403154a0435043107053607282714051904154a0325021303210708591a481538053405154a0a15021505130))).map Grid.toRows)
private def box11986_7_gram12_run0 : Option (Grid 12) := box11986_7_gram12_run0Rows.map Grid.ofRows
private theorem box11986_7_gram12_run0_eq : (box11986_7_gram10_right.bind (run row11986Orientation.signs 32 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172403154a0435021304310b0a8403154a043504310403154a0435043107053607282714051904154a0325021303210708591a481538053405154a0a15021505130)) = box11986_7_gram12_run0 := by decide +kernel

private def box11986_7_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram12_run0.bind (run row11986Orientation.signs 32 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172))).map Grid.toRows)
private def box11986_7_gram12_run32 : Option (Grid 12) := box11986_7_gram12_run32Rows.map Grid.ofRows
private theorem box11986_7_gram12_run32_eq : (box11986_7_gram12_run0.bind (run row11986Orientation.signs 32 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172)) = box11986_7_gram12_run32 := by decide +kernel

private theorem box11986_7_gram12_run : box11986_7_gram10_right.bind (run row11986Orientation.signs 64 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172403154a0435021304310b0a8403154a043504310403154a0435043107053607282714051904154a0325021303210708591a481538053405154a0a15021505130) = box11986_7_gram12_run32 :=
  run_from_eq row11986Orientation.signs 32 32 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172403154a0435021304310b0a8403154a043504310403154a0435043107053607282714051904154a0325021303210708591a481538053405154a0a15021505130 box11986_7_gram12_run0_eq (box11986_7_gram12_run32_eq)

private def box11986_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram12_run32 0 0 0 10 (96188423304000) false).map Grid.toRows)
private def box11986_7_gram12_left : Option (Grid 12) := box11986_7_gram12_leftRows.map Grid.ofRows
private theorem box11986_7_gram12_left_eq : splitChild? row11986Orientation.signs box11986_7_gram12_run32 0 0 0 10 (96188423304000) false = box11986_7_gram12_left := by decide +kernel

private def box11986_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram12_run32 0 0 0 10 (96188423304000) true).map Grid.toRows)
private def box11986_7_gram12_right : Option (Grid 12) := box11986_7_gram12_rightRows.map Grid.ofRows
private theorem box11986_7_gram12_right_eq : splitChild? row11986Orientation.signs box11986_7_gram12_run32 0 0 0 10 (96188423304000) true = box11986_7_gram12_right := by decide +kernel

private def box11986_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram12_left.bind (run row11986Orientation.signs 32 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a0535043906270329271a341403184a054a032a0b480435071302130431074ba95a8b0a87285a8759184a7538453a2538253a341403184a054a043a032a081a0a780b480a3504310))).map Grid.toRows)
private def box11986_7_gram13_run0 : Option (Grid 12) := box11986_7_gram13_run0Rows.map Grid.ofRows
private theorem box11986_7_gram13_run0_eq : (box11986_7_gram12_left.bind (run row11986Orientation.signs 32 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a0535043906270329271a341403184a054a032a0b480435071302130431074ba95a8b0a87285a8759184a7538453a2538253a341403184a054a043a032a081a0a780b480a3504310)) = box11986_7_gram13_run0 := by decide +kernel

private def box11986_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram13_run0.bind (run row11986Orientation.signs 32 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a053504390627032))).map Grid.toRows)
private def box11986_7_gram13_run32 : Option (Grid 12) := box11986_7_gram13_run32Rows.map Grid.ofRows
private theorem box11986_7_gram13_run32_eq : (box11986_7_gram13_run0.bind (run row11986Orientation.signs 32 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a053504390627032)) = box11986_7_gram13_run32 := by decide +kernel

private def box11986_7_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram13_run32.bind (run row11986Orientation.signs 14 0x543254a043104298928532858294927442a384537453a2538253a053))).map Grid.toRows)
private def box11986_7_gram13_run64 : Option (Grid 12) := box11986_7_gram13_run64Rows.map Grid.ofRows
private theorem box11986_7_gram13_run64_eq : (box11986_7_gram13_run32.bind (run row11986Orientation.signs 14 0x543254a043104298928532858294927442a384537453a2538253a053)) = box11986_7_gram13_run64 := by decide +kernel

private theorem box11986_7_gram13_run : box11986_7_gram12_left.bind (run row11986Orientation.signs 78 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a0535043906270329271a341403184a054a032a0b480435071302130431074ba95a8b0a87285a8759184a7538453a2538253a341403184a054a043a032a081a0a780b480a3504310) = box11986_7_gram13_run64 :=
  run_from_eq row11986Orientation.signs 32 46 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a0535043906270329271a341403184a054a032a0b480435071302130431074ba95a8b0a87285a8759184a7538453a2538253a341403184a054a043a032a081a0a780b480a3504310 box11986_7_gram13_run0_eq (run_from_eq row11986Orientation.signs 32 14 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a053504390627032 box11986_7_gram13_run32_eq (box11986_7_gram13_run64_eq))

def box11986_7_gram13 : Tree 12 := .close 78 0x543254a043104298928532858294927442a384537453a2538253a0539543504393729271a341403184a054a032a09580a35043505430431074ba42977285a8759384918490848073a75384537453a25382534253a0535043906270329271a341403184a054a032a0b480435071302130431074ba95a8b0a87285a8759184a7538453a2538253a341403184a054a043a032a081a0a780b480a3504310
private theorem box11986_7_gram13_checked : box11986_7_gram13.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram13_run (by decide +kernel)

private def box11986_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram12_right.bind (run row11986Orientation.signs 12 0xa5405430431040a5a05350a1a051405154a051a0a180a310))).map Grid.toRows)
private def box11986_7_gram14_run0 : Option (Grid 12) := box11986_7_gram14_run0Rows.map Grid.ofRows
private theorem box11986_7_gram14_run0_eq : (box11986_7_gram12_right.bind (run row11986Orientation.signs 12 0xa5405430431040a5a05350a1a051405154a051a0a180a310)) = box11986_7_gram14_run0 := by decide +kernel

private theorem box11986_7_gram14_run : box11986_7_gram12_right.bind (run row11986Orientation.signs 12 0xa5405430431040a5a05350a1a051405154a051a0a180a310) = box11986_7_gram14_run0 :=
  box11986_7_gram14_run0_eq

def box11986_7_gram14 : Tree 12 := .close 12 0xa5405430431040a5a05350a1a051405154a051a0a180a310
private theorem box11986_7_gram14_checked : box11986_7_gram14.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram14_run (by decide +kernel)

def box11986_7_gram12 : Tree 12 := .split 64 0x84ba8453a253a3414031b4804350431080738453403154a043504310403154a043504310403154a0435043103210403154a043509071403154a0435043109172403154a0435021304310b0a8403154a043504310403154a0435043107053607282714051904154a0325021303210708591a481538053405154a0a15021505130 0 10 (96188423304000) box11986_7_gram13 box11986_7_gram14
private theorem box11986_7_gram12_checked : box11986_7_gram12.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram12_run box11986_7_gram12_left_eq box11986_7_gram12_right_eq box11986_7_gram13_checked box11986_7_gram14_checked

def box11986_7_gram10 : Tree 12 := .split 0 0x0 0 5 (62564718581196) box11986_7_gram11 box11986_7_gram12
private theorem box11986_7_gram10_checked : box11986_7_gram10.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram10_run box11986_7_gram10_left_eq box11986_7_gram10_right_eq box11986_7_gram11_checked box11986_7_gram12_checked

private theorem box11986_7_gram15_run : box11986_7_gram9_right.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram9_right :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram9_right

private def box11986_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram9_right 0 0 0 5 (62564718581196) false).map Grid.toRows)
private def box11986_7_gram15_left : Option (Grid 12) := box11986_7_gram15_leftRows.map Grid.ofRows
private theorem box11986_7_gram15_left_eq : splitChild? row11986Orientation.signs box11986_7_gram9_right 0 0 0 5 (62564718581196) false = box11986_7_gram15_left := by decide +kernel

private def box11986_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram9_right 0 0 0 5 (62564718581196) true).map Grid.toRows)
private def box11986_7_gram15_right : Option (Grid 12) := box11986_7_gram15_rightRows.map Grid.ofRows
private theorem box11986_7_gram15_right_eq : splitChild? row11986Orientation.signs box11986_7_gram9_right 0 0 0 5 (62564718581196) true = box11986_7_gram15_right := by decide +kernel

private def box11986_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130))).map Grid.toRows)
private def box11986_7_gram16_run0 : Option (Grid 12) := box11986_7_gram16_run0Rows.map Grid.ofRows
private theorem box11986_7_gram16_run0_eq : (box11986_7_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130)) = box11986_7_gram16_run0 := by decide +kernel

private theorem box11986_7_gram16_run : box11986_7_gram15_left.bind (run row11986Orientation.signs 2 0xa0515130) = box11986_7_gram16_run0 :=
  box11986_7_gram16_run0_eq

def box11986_7_gram16 : Tree 12 := .close 2 0xa0515130
private theorem box11986_7_gram16_checked : box11986_7_gram16.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram16_run (by decide +kernel)

private def box11986_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130))).map Grid.toRows)
private def box11986_7_gram17_run0 : Option (Grid 12) := box11986_7_gram17_run0Rows.map Grid.ofRows
private theorem box11986_7_gram17_run0_eq : (box11986_7_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130)) = box11986_7_gram17_run0 := by decide +kernel

private theorem box11986_7_gram17_run : box11986_7_gram15_right.bind (run row11986Orientation.signs 6 0xa150513050a1a051a1505130) = box11986_7_gram17_run0 :=
  box11986_7_gram17_run0_eq

def box11986_7_gram17 : Tree 12 := .close 6 0xa150513050a1a051a1505130
private theorem box11986_7_gram17_checked : box11986_7_gram17.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram17_run (by decide +kernel)

def box11986_7_gram15 : Tree 12 := .split 0 0x0 0 5 (62564718581196) box11986_7_gram16 box11986_7_gram17
private theorem box11986_7_gram15_checked : box11986_7_gram15.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram15_run box11986_7_gram15_left_eq box11986_7_gram15_right_eq box11986_7_gram16_checked box11986_7_gram17_checked

def box11986_7_gram9 : Tree 12 := .split 0 0x0 0 10 (133040072333992) box11986_7_gram10 box11986_7_gram15
private theorem box11986_7_gram9_checked : box11986_7_gram9.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram8_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram9_run box11986_7_gram9_left_eq box11986_7_gram9_right_eq box11986_7_gram10_checked box11986_7_gram15_checked

private def box11986_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram8_right.bind (run row11986Orientation.signs 3 0x917221707053))).map Grid.toRows)
private def box11986_7_gram18_run0 : Option (Grid 12) := box11986_7_gram18_run0Rows.map Grid.ofRows
private theorem box11986_7_gram18_run0_eq : (box11986_7_gram8_right.bind (run row11986Orientation.signs 3 0x917221707053)) = box11986_7_gram18_run0 := by decide +kernel

private theorem box11986_7_gram18_run : box11986_7_gram8_right.bind (run row11986Orientation.signs 3 0x917221707053) = box11986_7_gram18_run0 :=
  box11986_7_gram18_run0_eq

private def box11986_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram18_run0 0 0 0 10 (133040072333992) false).map Grid.toRows)
private def box11986_7_gram18_left : Option (Grid 12) := box11986_7_gram18_leftRows.map Grid.ofRows
private theorem box11986_7_gram18_left_eq : splitChild? row11986Orientation.signs box11986_7_gram18_run0 0 0 0 10 (133040072333992) false = box11986_7_gram18_left := by decide +kernel

private def box11986_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram18_run0 0 0 0 10 (133040072333992) true).map Grid.toRows)
private def box11986_7_gram18_right : Option (Grid 12) := box11986_7_gram18_rightRows.map Grid.ofRows
private theorem box11986_7_gram18_right_eq : splitChild? row11986Orientation.signs box11986_7_gram18_run0 0 0 0 10 (133040072333992) true = box11986_7_gram18_right := by decide +kernel

private def box11986_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780))).map Grid.toRows)
private def box11986_7_gram19_run0 : Option (Grid 12) := box11986_7_gram19_run0Rows.map Grid.ofRows
private theorem box11986_7_gram19_run0_eq : (box11986_7_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780)) = box11986_7_gram19_run0 := by decide +kernel

private theorem box11986_7_gram19_run : box11986_7_gram18_left.bind (run row11986Orientation.signs 2 0xa375a780) = box11986_7_gram19_run0 :=
  box11986_7_gram19_run0_eq

private def box11986_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram19_run0 0 0 0 5 (140931060739703) false).map Grid.toRows)
private def box11986_7_gram19_left : Option (Grid 12) := box11986_7_gram19_leftRows.map Grid.ofRows
private theorem box11986_7_gram19_left_eq : splitChild? row11986Orientation.signs box11986_7_gram19_run0 0 0 0 5 (140931060739703) false = box11986_7_gram19_left := by decide +kernel

private def box11986_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram19_run0 0 0 0 5 (140931060739703) true).map Grid.toRows)
private def box11986_7_gram19_right : Option (Grid 12) := box11986_7_gram19_rightRows.map Grid.ofRows
private theorem box11986_7_gram19_right_eq : splitChild? row11986Orientation.signs box11986_7_gram19_run0 0 0 0 5 (140931060739703) true = box11986_7_gram19_right := by decide +kernel

private theorem box11986_7_gram20_run : box11986_7_gram19_left.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram19_left :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram19_left

private def box11986_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram19_left 0 0 0 10 (96188423304000) false).map Grid.toRows)
private def box11986_7_gram20_left : Option (Grid 12) := box11986_7_gram20_leftRows.map Grid.ofRows
private theorem box11986_7_gram20_left_eq : splitChild? row11986Orientation.signs box11986_7_gram19_left 0 0 0 10 (96188423304000) false = box11986_7_gram20_left := by decide +kernel

private def box11986_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram19_left 0 0 0 10 (96188423304000) true).map Grid.toRows)
private def box11986_7_gram20_right : Option (Grid 12) := box11986_7_gram20_rightRows.map Grid.ofRows
private theorem box11986_7_gram20_right_eq : splitChild? row11986Orientation.signs box11986_7_gram19_left 0 0 0 10 (96188423304000) true = box11986_7_gram20_right := by decide +kernel

private def box11986_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram20_left.bind (run row11986Orientation.signs 12 0x9071728591a490a48253513240a182a032a0a250a130a310))).map Grid.toRows)
private def box11986_7_gram21_run0 : Option (Grid 12) := box11986_7_gram21_run0Rows.map Grid.ofRows
private theorem box11986_7_gram21_run0_eq : (box11986_7_gram20_left.bind (run row11986Orientation.signs 12 0x9071728591a490a48253513240a182a032a0a250a130a310)) = box11986_7_gram21_run0 := by decide +kernel

private theorem box11986_7_gram21_run : box11986_7_gram20_left.bind (run row11986Orientation.signs 12 0x9071728591a490a48253513240a182a032a0a250a130a310) = box11986_7_gram21_run0 :=
  box11986_7_gram21_run0_eq

private def box11986_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram21_run0 0 0 0 5 (122456948214657) false).map Grid.toRows)
private def box11986_7_gram21_left : Option (Grid 12) := box11986_7_gram21_leftRows.map Grid.ofRows
private theorem box11986_7_gram21_left_eq : splitChild? row11986Orientation.signs box11986_7_gram21_run0 0 0 0 5 (122456948214657) false = box11986_7_gram21_left := by decide +kernel

private def box11986_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram21_run0 0 0 0 5 (122456948214657) true).map Grid.toRows)
private def box11986_7_gram21_right : Option (Grid 12) := box11986_7_gram21_rightRows.map Grid.ofRows
private theorem box11986_7_gram21_right_eq : splitChild? row11986Orientation.signs box11986_7_gram21_run0 0 0 0 5 (122456948214657) true = box11986_7_gram21_right := by decide +kernel

private def box11986_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram21_left.bind (run row11986Orientation.signs 21 0x5410409890729271907184a054a02170728591a482538053917271324051a94154a03250a15021505130))).map Grid.toRows)
private def box11986_7_gram22_run0 : Option (Grid 12) := box11986_7_gram22_run0Rows.map Grid.ofRows
private theorem box11986_7_gram22_run0_eq : (box11986_7_gram21_left.bind (run row11986Orientation.signs 21 0x5410409890729271907184a054a02170728591a482538053917271324051a94154a03250a15021505130)) = box11986_7_gram22_run0 := by decide +kernel

private theorem box11986_7_gram22_run : box11986_7_gram21_left.bind (run row11986Orientation.signs 21 0x5410409890729271907184a054a02170728591a482538053917271324051a94154a03250a15021505130) = box11986_7_gram22_run0 :=
  box11986_7_gram22_run0_eq

def box11986_7_gram22 : Tree 12 := .close 21 0x5410409890729271907184a054a02170728591a482538053917271324051a94154a03250a15021505130
private theorem box11986_7_gram22_checked : box11986_7_gram22.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram22_run (by decide +kernel)

private def box11986_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram21_right.bind (run row11986Orientation.signs 20 0x219792b691a4b980a980b2702170b0a880a570a5a853a75370539072905292719580a35021505130))).map Grid.toRows)
private def box11986_7_gram23_run0 : Option (Grid 12) := box11986_7_gram23_run0Rows.map Grid.ofRows
private theorem box11986_7_gram23_run0_eq : (box11986_7_gram21_right.bind (run row11986Orientation.signs 20 0x219792b691a4b980a980b2702170b0a880a570a5a853a75370539072905292719580a35021505130)) = box11986_7_gram23_run0 := by decide +kernel

private theorem box11986_7_gram23_run : box11986_7_gram21_right.bind (run row11986Orientation.signs 20 0x219792b691a4b980a980b2702170b0a880a570a5a853a75370539072905292719580a35021505130) = box11986_7_gram23_run0 :=
  box11986_7_gram23_run0_eq

def box11986_7_gram23 : Tree 12 := .close 20 0x219792b691a4b980a980b2702170b0a880a570a5a853a75370539072905292719580a35021505130
private theorem box11986_7_gram23_checked : box11986_7_gram23.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram23_run (by decide +kernel)

def box11986_7_gram21 : Tree 12 := .split 12 0x9071728591a490a48253513240a182a032a0a250a130a310 0 5 (122456948214657) box11986_7_gram22 box11986_7_gram23
private theorem box11986_7_gram21_checked : box11986_7_gram21.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram21_run box11986_7_gram21_left_eq box11986_7_gram21_right_eq box11986_7_gram22_checked box11986_7_gram23_checked

private def box11986_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram20_right.bind (run row11986Orientation.signs 4 0xa310b0a891a4a130))).map Grid.toRows)
private def box11986_7_gram24_run0 : Option (Grid 12) := box11986_7_gram24_run0Rows.map Grid.ofRows
private theorem box11986_7_gram24_run0_eq : (box11986_7_gram20_right.bind (run row11986Orientation.signs 4 0xa310b0a891a4a130)) = box11986_7_gram24_run0 := by decide +kernel

private theorem box11986_7_gram24_run : box11986_7_gram20_right.bind (run row11986Orientation.signs 4 0xa310b0a891a4a130) = box11986_7_gram24_run0 :=
  box11986_7_gram24_run0_eq

private def box11986_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram24_run0 0 0 0 5 (122456948214657) false).map Grid.toRows)
private def box11986_7_gram24_left : Option (Grid 12) := box11986_7_gram24_leftRows.map Grid.ofRows
private theorem box11986_7_gram24_left_eq : splitChild? row11986Orientation.signs box11986_7_gram24_run0 0 0 0 5 (122456948214657) false = box11986_7_gram24_left := by decide +kernel

private def box11986_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram24_run0 0 0 0 5 (122456948214657) true).map Grid.toRows)
private def box11986_7_gram24_right : Option (Grid 12) := box11986_7_gram24_rightRows.map Grid.ofRows
private theorem box11986_7_gram24_right_eq : splitChild? row11986Orientation.signs box11986_7_gram24_run0 0 0 0 5 (122456948214657) true = box11986_7_gram24_right := by decide +kernel

private def box11986_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram24_left.bind (run row11986Orientation.signs 32 0xa194a1848490a98084ba917290729271405154a0b480b87021708450728591a4825370534051a94154a03250b0a890a8a87591a482a37083a7538153715380539172405154a032a051a0a350a250a15021505130))).map Grid.toRows)
private def box11986_7_gram25_run0 : Option (Grid 12) := box11986_7_gram25_run0Rows.map Grid.ofRows
private theorem box11986_7_gram25_run0_eq : (box11986_7_gram24_left.bind (run row11986Orientation.signs 32 0xa194a1848490a98084ba917290729271405154a0b480b87021708450728591a4825370534051a94154a03250b0a890a8a87591a482a37083a7538153715380539172405154a032a051a0a350a250a15021505130)) = box11986_7_gram25_run0 := by decide +kernel

private def box11986_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram25_run0.bind (run row11986Orientation.signs 10 0xa194a1848490a98084ba917290729271405154a0))).map Grid.toRows)
private def box11986_7_gram25_run32 : Option (Grid 12) := box11986_7_gram25_run32Rows.map Grid.ofRows
private theorem box11986_7_gram25_run32_eq : (box11986_7_gram25_run0.bind (run row11986Orientation.signs 10 0xa194a1848490a98084ba917290729271405154a0)) = box11986_7_gram25_run32 := by decide +kernel

private theorem box11986_7_gram25_run : box11986_7_gram24_left.bind (run row11986Orientation.signs 42 0xa194a1848490a98084ba917290729271405154a0b480b87021708450728591a4825370534051a94154a03250b0a890a8a87591a482a37083a7538153715380539172405154a032a051a0a350a250a15021505130) = box11986_7_gram25_run32 :=
  run_from_eq row11986Orientation.signs 32 10 0xa194a1848490a98084ba917290729271405154a0b480b87021708450728591a4825370534051a94154a03250b0a890a8a87591a482a37083a7538153715380539172405154a032a051a0a350a250a15021505130 box11986_7_gram25_run0_eq (box11986_7_gram25_run32_eq)

def box11986_7_gram25 : Tree 12 := .close 42 0xa194a1848490a98084ba917290729271405154a0b480b87021708450728591a4825370534051a94154a03250b0a890a8a87591a482a37083a7538153715380539172405154a032a051a0a350a250a15021505130
private theorem box11986_7_gram25_checked : box11986_7_gram25.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram25_run (by decide +kernel)

private def box11986_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram24_right.bind (run row11986Orientation.signs 15 0xb296b97090729271907172858253917290529271217082a532a57053a250))).map Grid.toRows)
private def box11986_7_gram26_run0 : Option (Grid 12) := box11986_7_gram26_run0Rows.map Grid.ofRows
private theorem box11986_7_gram26_run0_eq : (box11986_7_gram24_right.bind (run row11986Orientation.signs 15 0xb296b97090729271907172858253917290529271217082a532a57053a250)) = box11986_7_gram26_run0 := by decide +kernel

private theorem box11986_7_gram26_run : box11986_7_gram24_right.bind (run row11986Orientation.signs 15 0xb296b97090729271907172858253917290529271217082a532a57053a250) = box11986_7_gram26_run0 :=
  box11986_7_gram26_run0_eq

private def box11986_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram26_run0 0 0 0 10 (114614247818996) false).map Grid.toRows)
private def box11986_7_gram26_left : Option (Grid 12) := box11986_7_gram26_leftRows.map Grid.ofRows
private theorem box11986_7_gram26_left_eq : splitChild? row11986Orientation.signs box11986_7_gram26_run0 0 0 0 10 (114614247818996) false = box11986_7_gram26_left := by decide +kernel

private def box11986_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram26_run0 0 0 0 10 (114614247818996) true).map Grid.toRows)
private def box11986_7_gram26_right : Option (Grid 12) := box11986_7_gram26_rightRows.map Grid.ofRows
private theorem box11986_7_gram26_right_eq : splitChild? row11986Orientation.signs box11986_7_gram26_run0 0 0 0 10 (114614247818996) true = box11986_7_gram26_right := by decide +kernel

private def box11986_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram26_left.bind (run row11986Orientation.signs 32 0xa2b7b296a7b2b9629271b970a2b7b29671839072b96292719071b970b270917081702170b0a880a570a57285a87591a4a75382538153a94132a051a0a350a250a130))).map Grid.toRows)
private def box11986_7_gram27_run0 : Option (Grid 12) := box11986_7_gram27_run0Rows.map Grid.ofRows
private theorem box11986_7_gram27_run0_eq : (box11986_7_gram26_left.bind (run row11986Orientation.signs 32 0xa2b7b296a7b2b9629271b970a2b7b29671839072b96292719071b970b270917081702170b0a880a570a57285a87591a4a75382538153a94132a051a0a350a250a130)) = box11986_7_gram27_run0 := by decide +kernel

private def box11986_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram27_run0.bind (run row11986Orientation.signs 1 0xa2b7))).map Grid.toRows)
private def box11986_7_gram27_run32 : Option (Grid 12) := box11986_7_gram27_run32Rows.map Grid.ofRows
private theorem box11986_7_gram27_run32_eq : (box11986_7_gram27_run0.bind (run row11986Orientation.signs 1 0xa2b7)) = box11986_7_gram27_run32 := by decide +kernel

private theorem box11986_7_gram27_run : box11986_7_gram26_left.bind (run row11986Orientation.signs 33 0xa2b7b296a7b2b9629271b970a2b7b29671839072b96292719071b970b270917081702170b0a880a570a57285a87591a4a75382538153a94132a051a0a350a250a130) = box11986_7_gram27_run32 :=
  run_from_eq row11986Orientation.signs 32 1 0xa2b7b296a7b2b9629271b970a2b7b29671839072b96292719071b970b270917081702170b0a880a570a57285a87591a4a75382538153a94132a051a0a350a250a130 box11986_7_gram27_run0_eq (box11986_7_gram27_run32_eq)

def box11986_7_gram27 : Tree 12 := .close 33 0xa2b7b296a7b2b9629271b970a2b7b29671839072b96292719071b970b270917081702170b0a880a570a57285a87591a4a75382538153a94132a051a0a350a250a130
private theorem box11986_7_gram27_checked : box11986_7_gram27.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram27_run (by decide +kernel)

private def box11986_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram26_right.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2a2b7b296b970b072b296b970b072b2969071b9709172b0729072b0a8b2967285a875a75392719071b9702170a310b0a882a57285a87591a4a7538253a94132a0a250a130a310))).map Grid.toRows)
private def box11986_7_gram28_run0 : Option (Grid 12) := box11986_7_gram28_run0Rows.map Grid.ofRows
private theorem box11986_7_gram28_run0_eq : (box11986_7_gram26_right.bind (run row11986Orientation.signs 32 0xa194a980a13080a5a875a375a7b2a2b7b296b970b072b296b970b072b2969071b9709172b0729072b0a8b2967285a875a75392719071b9702170a310b0a882a57285a87591a4a7538253a94132a0a250a130a310)) = box11986_7_gram28_run0 := by decide +kernel

private def box11986_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram28_run0.bind (run row11986Orientation.signs 10 0xa194a980a13080a5a875a375a7b2a2b7b296b970))).map Grid.toRows)
private def box11986_7_gram28_run32 : Option (Grid 12) := box11986_7_gram28_run32Rows.map Grid.ofRows
private theorem box11986_7_gram28_run32_eq : (box11986_7_gram28_run0.bind (run row11986Orientation.signs 10 0xa194a980a13080a5a875a375a7b2a2b7b296b970)) = box11986_7_gram28_run32 := by decide +kernel

private theorem box11986_7_gram28_run : box11986_7_gram26_right.bind (run row11986Orientation.signs 42 0xa194a980a13080a5a875a375a7b2a2b7b296b970b072b296b970b072b2969071b9709172b0729072b0a8b2967285a875a75392719071b9702170a310b0a882a57285a87591a4a7538253a94132a0a250a130a310) = box11986_7_gram28_run32 :=
  run_from_eq row11986Orientation.signs 32 10 0xa194a980a13080a5a875a375a7b2a2b7b296b970b072b296b970b072b2969071b9709172b0729072b0a8b2967285a875a75392719071b9702170a310b0a882a57285a87591a4a7538253a94132a0a250a130a310 box11986_7_gram28_run0_eq (box11986_7_gram28_run32_eq)

def box11986_7_gram28 : Tree 12 := .close 42 0xa194a980a13080a5a875a375a7b2a2b7b296b970b072b296b970b072b2969071b9709172b0729072b0a8b2967285a875a75392719071b9702170a310b0a882a57285a87591a4a7538253a94132a0a250a130a310
private theorem box11986_7_gram28_checked : box11986_7_gram28.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram28_run (by decide +kernel)

def box11986_7_gram26 : Tree 12 := .split 15 0xb296b97090729271907172858253917290529271217082a532a57053a250 0 10 (114614247818996) box11986_7_gram27 box11986_7_gram28
private theorem box11986_7_gram26_checked : box11986_7_gram26.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram24_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram26_run box11986_7_gram26_left_eq box11986_7_gram26_right_eq box11986_7_gram27_checked box11986_7_gram28_checked

def box11986_7_gram24 : Tree 12 := .split 4 0xa310b0a891a4a130 0 5 (122456948214657) box11986_7_gram25 box11986_7_gram26
private theorem box11986_7_gram24_checked : box11986_7_gram24.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram24_run box11986_7_gram24_left_eq box11986_7_gram24_right_eq box11986_7_gram25_checked box11986_7_gram26_checked

def box11986_7_gram20 : Tree 12 := .split 0 0x0 0 10 (96188423304000) box11986_7_gram21 box11986_7_gram24
private theorem box11986_7_gram20_checked : box11986_7_gram20.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram20_run box11986_7_gram20_left_eq box11986_7_gram20_right_eq box11986_7_gram21_checked box11986_7_gram24_checked

private def box11986_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram19_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_7_gram29_run0 : Option (Grid 12) := box11986_7_gram29_run0Rows.map Grid.ofRows
private theorem box11986_7_gram29_run0_eq : (box11986_7_gram19_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_7_gram29_run0 := by decide +kernel

private theorem box11986_7_gram29_run : box11986_7_gram19_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_7_gram29_run0 :=
  box11986_7_gram29_run0_eq

def box11986_7_gram29 : Tree 12 := .close 1 0x5130
private theorem box11986_7_gram29_checked : box11986_7_gram29.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram19_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram29_run (by decide +kernel)

def box11986_7_gram19 : Tree 12 := .split 2 0xa375a780 0 5 (140931060739703) box11986_7_gram20 box11986_7_gram29
private theorem box11986_7_gram19_checked : box11986_7_gram19.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram18_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram19_run box11986_7_gram19_left_eq box11986_7_gram19_right_eq box11986_7_gram20_checked box11986_7_gram29_checked

private theorem box11986_7_gram30_run : box11986_7_gram18_right.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram18_right :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram18_right

private def box11986_7_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram18_right 0 0 0 5 (140931060739703) false).map Grid.toRows)
private def box11986_7_gram30_left : Option (Grid 12) := box11986_7_gram30_leftRows.map Grid.ofRows
private theorem box11986_7_gram30_left_eq : splitChild? row11986Orientation.signs box11986_7_gram18_right 0 0 0 5 (140931060739703) false = box11986_7_gram30_left := by decide +kernel

private def box11986_7_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram18_right 0 0 0 5 (140931060739703) true).map Grid.toRows)
private def box11986_7_gram30_right : Option (Grid 12) := box11986_7_gram30_rightRows.map Grid.ofRows
private theorem box11986_7_gram30_right_eq : splitChild? row11986Orientation.signs box11986_7_gram18_right 0 0 0 5 (140931060739703) true = box11986_7_gram30_right := by decide +kernel

private theorem box11986_7_gram31_run : box11986_7_gram30_left.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram30_left :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram30_left

private def box11986_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram30_left 0 0 0 10 (169891721363984) false).map Grid.toRows)
private def box11986_7_gram31_left : Option (Grid 12) := box11986_7_gram31_leftRows.map Grid.ofRows
private theorem box11986_7_gram31_left_eq : splitChild? row11986Orientation.signs box11986_7_gram30_left 0 0 0 10 (169891721363984) false = box11986_7_gram31_left := by decide +kernel

private def box11986_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram30_left 0 0 0 10 (169891721363984) true).map Grid.toRows)
private def box11986_7_gram31_right : Option (Grid 12) := box11986_7_gram31_rightRows.map Grid.ofRows
private theorem box11986_7_gram31_right_eq : splitChild? row11986Orientation.signs box11986_7_gram30_left 0 0 0 10 (169891721363984) true = box11986_7_gram31_right := by decide +kernel

private theorem box11986_7_gram32_run : box11986_7_gram31_left.bind (run row11986Orientation.signs 0 0x0) = box11986_7_gram31_left :=
  run_from_zero row11986Orientation.signs 0 box11986_7_gram31_left

private def box11986_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram31_left 0 0 0 5 (122456948214657) false).map Grid.toRows)
private def box11986_7_gram32_left : Option (Grid 12) := box11986_7_gram32_leftRows.map Grid.ofRows
private theorem box11986_7_gram32_left_eq : splitChild? row11986Orientation.signs box11986_7_gram31_left 0 0 0 5 (122456948214657) false = box11986_7_gram32_left := by decide +kernel

private def box11986_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram31_left 0 0 0 5 (122456948214657) true).map Grid.toRows)
private def box11986_7_gram32_right : Option (Grid 12) := box11986_7_gram32_rightRows.map Grid.ofRows
private theorem box11986_7_gram32_right_eq : splitChild? row11986Orientation.signs box11986_7_gram31_left 0 0 0 5 (122456948214657) true = box11986_7_gram32_right := by decide +kernel

private def box11986_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram32_left.bind (run row11986Orientation.signs 6 0x541040a554a151a0a1505130))).map Grid.toRows)
private def box11986_7_gram33_run0 : Option (Grid 12) := box11986_7_gram33_run0Rows.map Grid.ofRows
private theorem box11986_7_gram33_run0_eq : (box11986_7_gram32_left.bind (run row11986Orientation.signs 6 0x541040a554a151a0a1505130)) = box11986_7_gram33_run0 := by decide +kernel

private theorem box11986_7_gram33_run : box11986_7_gram32_left.bind (run row11986Orientation.signs 6 0x541040a554a151a0a1505130) = box11986_7_gram33_run0 :=
  box11986_7_gram33_run0_eq

def box11986_7_gram33 : Tree 12 := .close 6 0x541040a554a151a0a1505130
private theorem box11986_7_gram33_checked : box11986_7_gram33.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram33_run (by decide +kernel)

private def box11986_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram32_right.bind (run row11986Orientation.signs 32 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a1505120))).map Grid.toRows)
private def box11986_7_gram34_run0 : Option (Grid 12) := box11986_7_gram34_run0Rows.map Grid.ofRows
private theorem box11986_7_gram34_run0_eq : (box11986_7_gram32_right.bind (run row11986Orientation.signs 32 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a1505120)) = box11986_7_gram34_run0 := by decide +kernel

private def box11986_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram34_run0.bind (run row11986Orientation.signs 2 0x40a54031))).map Grid.toRows)
private def box11986_7_gram34_run32 : Option (Grid 12) := box11986_7_gram34_run32Rows.map Grid.ofRows
private theorem box11986_7_gram34_run32_eq : (box11986_7_gram34_run0.bind (run row11986Orientation.signs 2 0x40a54031)) = box11986_7_gram34_run32 := by decide +kernel

private theorem box11986_7_gram34_run : box11986_7_gram32_right.bind (run row11986Orientation.signs 34 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a1505120) = box11986_7_gram34_run32 :=
  run_from_eq row11986Orientation.signs 32 2 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a1505120 box11986_7_gram34_run0_eq (box11986_7_gram34_run32_eq)

private def box11986_7_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram34_run32 0 0 0 10 (151465896848988) false).map Grid.toRows)
private def box11986_7_gram34_left : Option (Grid 12) := box11986_7_gram34_leftRows.map Grid.ofRows
private theorem box11986_7_gram34_left_eq : splitChild? row11986Orientation.signs box11986_7_gram34_run32 0 0 0 10 (151465896848988) false = box11986_7_gram34_left := by decide +kernel

private def box11986_7_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram34_run32 0 0 0 10 (151465896848988) true).map Grid.toRows)
private def box11986_7_gram34_right : Option (Grid 12) := box11986_7_gram34_rightRows.map Grid.ofRows
private theorem box11986_7_gram34_right_eq : splitChild? row11986Orientation.signs box11986_7_gram34_run32 0 0 0 10 (151465896848988) true = box11986_7_gram34_right := by decide +kernel

private def box11986_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram34_left.bind (run row11986Orientation.signs 32 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480741084ba74ba40a57483845354a0b4804310407174bab480403184a0b0a842a540a5a87591a454a37483a75384539172435154a051a021a0a780a250a130a310))).map Grid.toRows)
private def box11986_7_gram35_run0 : Option (Grid 12) := box11986_7_gram35_run0Rows.map Grid.ofRows
private theorem box11986_7_gram35_run0_eq : (box11986_7_gram34_left.bind (run row11986Orientation.signs 32 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480741084ba74ba40a57483845354a0b4804310407174bab480403184a0b0a842a540a5a87591a454a37483a75384539172435154a051a021a0a780a250a130a310)) = box11986_7_gram35_run0 := by decide +kernel

private def box11986_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram35_run0.bind (run row11986Orientation.signs 32 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480))).map Grid.toRows)
private def box11986_7_gram35_run32 : Option (Grid 12) := box11986_7_gram35_run32Rows.map Grid.ofRows
private theorem box11986_7_gram35_run32_eq : (box11986_7_gram35_run0.bind (run row11986Orientation.signs 32 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480)) = box11986_7_gram35_run32 := by decide +kernel

private def box11986_7_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram35_run32.bind (run row11986Orientation.signs 32 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a59174))).map Grid.toRows)
private def box11986_7_gram35_run64 : Option (Grid 12) := box11986_7_gram35_run64Rows.map Grid.ofRows
private theorem box11986_7_gram35_run64_eq : (box11986_7_gram35_run32.bind (run row11986Orientation.signs 32 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a59174)) = box11986_7_gram35_run64 := by decide +kernel

private def box11986_7_gram35_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram35_run64.bind (run row11986Orientation.signs 16 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b271))).map Grid.toRows)
private def box11986_7_gram35_run96 : Option (Grid 12) := box11986_7_gram35_run96Rows.map Grid.ofRows
private theorem box11986_7_gram35_run96_eq : (box11986_7_gram35_run64.bind (run row11986Orientation.signs 16 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b271)) = box11986_7_gram35_run96 := by decide +kernel

private theorem box11986_7_gram35_run : box11986_7_gram34_left.bind (run row11986Orientation.signs 112 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480741084ba74ba40a57483845354a0b4804310407174bab480403184a0b0a842a540a5a87591a454a37483a75384539172435154a051a021a0a780a250a130a310) = box11986_7_gram35_run96 :=
  run_from_eq row11986Orientation.signs 32 80 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480741084ba74ba40a57483845354a0b4804310407174bab480403184a0b0a842a540a5a87591a454a37483a75384539172435154a051a021a0a780a250a130a310 box11986_7_gram35_run0_eq (run_from_eq row11986Orientation.signs 32 48 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480 box11986_7_gram35_run32_eq (run_from_eq row11986Orientation.signs 32 16 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a59174 box11986_7_gram35_run64_eq (box11986_7_gram35_run96_eq)))

def box11986_7_gram35 : Tree 12 := .close 112 0x5042407154a042a074ba42b74297b29640a57183a75374538153b472b962b2719271407154a0b9704250a340514043104297b29640a54375b1a491745174718374538153b4729172907292719071407154a042a0b97043104297b29640a5917451747183745381539271907154a0b970431040a59174517490747453907292719071407154a0431074ba917474534071b470431074ba40a57453407154a0b480741084ba74ba40a57483845354a0b4804310407174bab480403184a0b0a842a540a5a87591a454a37483a75384539172435154a051a021a0a780a250a130a310
private theorem box11986_7_gram35_checked : box11986_7_gram35.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram35_run (by decide +kernel)

private def box11986_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram34_right.bind (run row11986Orientation.signs 32 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183a7538153403151a0b470a310431074ba40a5a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a3104310))).map Grid.toRows)
private def box11986_7_gram36_run0 : Option (Grid 12) := box11986_7_gram36_run0Rows.map Grid.ofRows
private theorem box11986_7_gram36_run0_eq : (box11986_7_gram34_right.bind (run row11986Orientation.signs 32 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183a7538153403151a0b470a310431074ba40a5a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a3104310)) = box11986_7_gram36_run0 := by decide +kernel

private def box11986_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram36_run0.bind (run row11986Orientation.signs 30 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183))).map Grid.toRows)
private def box11986_7_gram36_run32 : Option (Grid 12) := box11986_7_gram36_run32Rows.map Grid.ofRows
private theorem box11986_7_gram36_run32_eq : (box11986_7_gram36_run0.bind (run row11986Orientation.signs 30 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183)) = box11986_7_gram36_run32 := by decide +kernel

private theorem box11986_7_gram36_run : box11986_7_gram34_right.bind (run row11986Orientation.signs 62 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183a7538153403151a0b470a310431074ba40a5a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a3104310) = box11986_7_gram36_run32 :=
  run_from_eq row11986Orientation.signs 32 30 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183a7538153403151a0b470a310431074ba40a5a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a3104310 box11986_7_gram36_run0_eq (box11986_7_gram36_run32_eq)

def box11986_7_gram36 : Tree 12 := .close 62 0xba74a753745354a0b470a3407410431074bab0a840a5a875b07454a37183a753745381534071704151a0b470a310431074ba40a5a375a15454a37183a7538153403151a0b470a310431074ba40a5a15454a3a7837453403154a051a0b4807410a3104310b0a840a5a15454a3748384534351403154a051a0a3104310
private theorem box11986_7_gram36_checked : box11986_7_gram36.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram34_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram36_run (by decide +kernel)

def box11986_7_gram34 : Tree 12 := .split 34 0x40a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a0431040a5403154a08170431040a5705354a0a1505120 0 10 (151465896848988) box11986_7_gram35 box11986_7_gram36
private theorem box11986_7_gram34_checked : box11986_7_gram34.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram32_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram34_run box11986_7_gram34_left_eq box11986_7_gram34_right_eq box11986_7_gram35_checked box11986_7_gram36_checked

def box11986_7_gram32 : Tree 12 := .split 0 0x0 0 5 (122456948214657) box11986_7_gram33 box11986_7_gram34
private theorem box11986_7_gram32_checked : box11986_7_gram32.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram32_run box11986_7_gram32_left_eq box11986_7_gram32_right_eq box11986_7_gram33_checked box11986_7_gram34_checked

private def box11986_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram31_right.bind (run row11986Orientation.signs 32 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431084ba54bab48084534031431040314310907190414031a3104310b0a840a551a0a150))).map Grid.toRows)
private def box11986_7_gram37_run0 : Option (Grid 12) := box11986_7_gram37_run0Rows.map Grid.ofRows
private theorem box11986_7_gram37_run0_eq : (box11986_7_gram31_right.bind (run row11986Orientation.signs 32 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431084ba54bab48084534031431040314310907190414031a3104310b0a840a551a0a150)) = box11986_7_gram37_run0 := by decide +kernel

private def box11986_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram37_run0.bind (run row11986Orientation.signs 32 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031))).map Grid.toRows)
private def box11986_7_gram37_run32 : Option (Grid 12) := box11986_7_gram37_run32Rows.map Grid.ofRows
private theorem box11986_7_gram37_run32_eq : (box11986_7_gram37_run0.bind (run row11986Orientation.signs 32 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031)) = box11986_7_gram37_run32 := by decide +kernel

private def box11986_7_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram37_run32.bind (run row11986Orientation.signs 1 0x84ba))).map Grid.toRows)
private def box11986_7_gram37_run64 : Option (Grid 12) := box11986_7_gram37_run64Rows.map Grid.ofRows
private theorem box11986_7_gram37_run64_eq : (box11986_7_gram37_run32.bind (run row11986Orientation.signs 1 0x84ba)) = box11986_7_gram37_run64 := by decide +kernel

private theorem box11986_7_gram37_run : box11986_7_gram31_right.bind (run row11986Orientation.signs 65 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431084ba54bab48084534031431040314310907190414031a3104310b0a840a551a0a150) = box11986_7_gram37_run64 :=
  run_from_eq row11986Orientation.signs 32 33 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431084ba54bab48084534031431040314310907190414031a3104310b0a840a551a0a150 box11986_7_gram37_run0_eq (run_from_eq row11986Orientation.signs 32 1 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031 box11986_7_gram37_run32_eq (box11986_7_gram37_run64_eq))

private def box11986_7_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram37_run64 0 0 0 5 (122456948214657) false).map Grid.toRows)
private def box11986_7_gram37_left : Option (Grid 12) := box11986_7_gram37_leftRows.map Grid.ofRows
private theorem box11986_7_gram37_left_eq : splitChild? row11986Orientation.signs box11986_7_gram37_run64 0 0 0 5 (122456948214657) false = box11986_7_gram37_left := by decide +kernel

private def box11986_7_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_7_gram37_run64 0 0 0 5 (122456948214657) true).map Grid.toRows)
private def box11986_7_gram37_right : Option (Grid 12) := box11986_7_gram37_rightRows.map Grid.ofRows
private theorem box11986_7_gram37_right_eq : splitChild? row11986Orientation.signs box11986_7_gram37_run64 0 0 0 5 (122456948214657) true = box11986_7_gram37_right := by decide +kernel

private def box11986_7_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram37_left.bind (run row11986Orientation.signs 3 0x503151405130))).map Grid.toRows)
private def box11986_7_gram38_run0 : Option (Grid 12) := box11986_7_gram38_run0Rows.map Grid.ofRows
private theorem box11986_7_gram38_run0_eq : (box11986_7_gram37_left.bind (run row11986Orientation.signs 3 0x503151405130)) = box11986_7_gram38_run0 := by decide +kernel

private theorem box11986_7_gram38_run : box11986_7_gram37_left.bind (run row11986Orientation.signs 3 0x503151405130) = box11986_7_gram38_run0 :=
  box11986_7_gram38_run0_eq

def box11986_7_gram38 : Tree 12 := .close 3 0x503151405130
private theorem box11986_7_gram38_checked : box11986_7_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram37_left = true :=
  Tree.checkToFrom_close_eq box11986_7_gram38_run (by decide +kernel)

private def box11986_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram37_right.bind (run row11986Orientation.signs 30 0x40b770b4b0747083b073745380434031b480431074bab0a840a5b3a4a394a783748354838453a94380434031431040a5a394938454834031a9804310))).map Grid.toRows)
private def box11986_7_gram39_run0 : Option (Grid 12) := box11986_7_gram39_run0Rows.map Grid.ofRows
private theorem box11986_7_gram39_run0_eq : (box11986_7_gram37_right.bind (run row11986Orientation.signs 30 0x40b770b4b0747083b073745380434031b480431074bab0a840a5b3a4a394a783748354838453a94380434031431040a5a394938454834031a9804310)) = box11986_7_gram39_run0 := by decide +kernel

private theorem box11986_7_gram39_run : box11986_7_gram37_right.bind (run row11986Orientation.signs 30 0x40b770b4b0747083b073745380434031b480431074bab0a840a5b3a4a394a783748354838453a94380434031431040a5a394938454834031a9804310) = box11986_7_gram39_run0 :=
  box11986_7_gram39_run0_eq

def box11986_7_gram39 : Tree 12 := .close 30 0x40b770b4b0747083b073745380434031b480431074bab0a840a5b3a4a394a783748354838453a94380434031431040a5a394938454834031a9804310
private theorem box11986_7_gram39_checked : box11986_7_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram37_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram39_run (by decide +kernel)

def box11986_7_gram37 : Tree 12 := .split 65 0x84ba40a59084548384534031b480431084ba40a554a384534031b480431084ba40a5548384534031b480431084ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431084ba54bab48084534031431040314310907190414031a3104310b0a840a551a0a150 0 5 (122456948214657) box11986_7_gram38 box11986_7_gram39
private theorem box11986_7_gram37_checked : box11986_7_gram37.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram37_run box11986_7_gram37_left_eq box11986_7_gram37_right_eq box11986_7_gram38_checked box11986_7_gram39_checked

def box11986_7_gram31 : Tree 12 := .split 0 0x0 0 10 (169891721363984) box11986_7_gram32 box11986_7_gram37
private theorem box11986_7_gram31_checked : box11986_7_gram31.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram30_left = true :=
  Tree.checkToFrom_split_eq box11986_7_gram31_run box11986_7_gram31_left_eq box11986_7_gram31_right_eq box11986_7_gram32_checked box11986_7_gram37_checked

private def box11986_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_7_gram30_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_7_gram40_run0 : Option (Grid 12) := box11986_7_gram40_run0Rows.map Grid.ofRows
private theorem box11986_7_gram40_run0_eq : (box11986_7_gram30_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_7_gram40_run0 := by decide +kernel

private theorem box11986_7_gram40_run : box11986_7_gram30_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_7_gram40_run0 :=
  box11986_7_gram40_run0_eq

def box11986_7_gram40 : Tree 12 := .close 1 0x5130
private theorem box11986_7_gram40_checked : box11986_7_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram30_right = true :=
  Tree.checkToFrom_close_eq box11986_7_gram40_run (by decide +kernel)

def box11986_7_gram30 : Tree 12 := .split 0 0x0 0 5 (140931060739703) box11986_7_gram31 box11986_7_gram40
private theorem box11986_7_gram30_checked : box11986_7_gram30.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram30_run box11986_7_gram30_left_eq box11986_7_gram30_right_eq box11986_7_gram31_checked box11986_7_gram40_checked

def box11986_7_gram18 : Tree 12 := .split 3 0x917221707053 0 10 (133040072333992) box11986_7_gram19 box11986_7_gram30
private theorem box11986_7_gram18_checked : box11986_7_gram18.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram8_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram18_run box11986_7_gram18_left_eq box11986_7_gram18_right_eq box11986_7_gram19_checked box11986_7_gram30_checked

def box11986_7_gram8 : Tree 12 := .split 0 0x0 0 5 (103982835689612) box11986_7_gram9 box11986_7_gram18
theorem box11986_7_gram8_checked : box11986_7_gram8.checkToFrom row11986Orientation.signs (fun _ => false) box11986_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box11986_7_gram8_run box11986_7_gram8_left_eq box11986_7_gram8_right_eq box11986_7_gram9_checked box11986_7_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
