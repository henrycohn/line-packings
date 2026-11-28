module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram19_left.bind (run row27029Orientation.signs 2 0xa053a3b8))).map Grid.toRows)
private def box27029_12_gram20_run0 : Option (Grid 12) := box27029_12_gram20_run0Rows.map Grid.ofRows
private theorem box27029_12_gram20_run0_eq : (box27029_12_gram19_left.bind (run row27029Orientation.signs 2 0xa053a3b8)) = box27029_12_gram20_run0 := by decide +kernel

private theorem box27029_12_gram20_run : box27029_12_gram19_left.bind (run row27029Orientation.signs 2 0xa053a3b8) = box27029_12_gram20_run0 :=
  box27029_12_gram20_run0_eq

private def box27029_12_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram20_run0 0 0 1 11 (104426725544245) false).map Grid.toRows)
private def box27029_12_gram20_left : Option (Grid 12) := box27029_12_gram20_leftRows.map Grid.ofRows
private theorem box27029_12_gram20_left_eq : splitChild? row27029Orientation.signs box27029_12_gram20_run0 0 0 1 11 (104426725544245) false = box27029_12_gram20_left := by decide +kernel

private def box27029_12_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram20_run0 0 0 1 11 (104426725544245) true).map Grid.toRows)
private def box27029_12_gram20_right : Option (Grid 12) := box27029_12_gram20_rightRows.map Grid.ofRows
private theorem box27029_12_gram20_right_eq : splitChild? row27029Orientation.signs box27029_12_gram20_run0 0 0 1 11 (104426725544245) true = box27029_12_gram20_right := by decide +kernel

private def box27029_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram20_left.bind (run row27029Orientation.signs 2 0xa051a1b5))).map Grid.toRows)
private def box27029_12_gram21_run0 : Option (Grid 12) := box27029_12_gram21_run0Rows.map Grid.ofRows
private theorem box27029_12_gram21_run0_eq : (box27029_12_gram20_left.bind (run row27029Orientation.signs 2 0xa051a1b5)) = box27029_12_gram21_run0 := by decide +kernel

private theorem box27029_12_gram21_run : box27029_12_gram20_left.bind (run row27029Orientation.signs 2 0xa051a1b5) = box27029_12_gram21_run0 :=
  box27029_12_gram21_run0_eq

private def box27029_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram21_run0 0 0 3 11 (-79436896650868) false).map Grid.toRows)
private def box27029_12_gram21_left : Option (Grid 12) := box27029_12_gram21_leftRows.map Grid.ofRows
private theorem box27029_12_gram21_left_eq : splitChild? row27029Orientation.signs box27029_12_gram21_run0 0 0 3 11 (-79436896650868) false = box27029_12_gram21_left := by decide +kernel

private def box27029_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram21_run0 0 0 3 11 (-79436896650868) true).map Grid.toRows)
private def box27029_12_gram21_right : Option (Grid 12) := box27029_12_gram21_rightRows.map Grid.ofRows
private theorem box27029_12_gram21_right_eq : splitChild? row27029Orientation.signs box27029_12_gram21_run0 0 0 3 11 (-79436896650868) true = box27029_12_gram21_right := by decide +kernel

private def box27029_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram21_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483))).map Grid.toRows)
private def box27029_12_gram22_run0 : Option (Grid 12) := box27029_12_gram22_run0Rows.map Grid.ofRows
private theorem box27029_12_gram22_run0_eq : (box27029_12_gram21_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483)) = box27029_12_gram22_run0 := by decide +kernel

private theorem box27029_12_gram22_run : box27029_12_gram21_left.bind (run row27029Orientation.signs 3 0xa053a3b8b483) = box27029_12_gram22_run0 :=
  box27029_12_gram22_run0_eq

private def box27029_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram22_run0 0 0 1 11 (94010343105805) false).map Grid.toRows)
private def box27029_12_gram22_left : Option (Grid 12) := box27029_12_gram22_leftRows.map Grid.ofRows
private theorem box27029_12_gram22_left_eq : splitChild? row27029Orientation.signs box27029_12_gram22_run0 0 0 1 11 (94010343105805) false = box27029_12_gram22_left := by decide +kernel

private def box27029_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram22_run0 0 0 1 11 (94010343105805) true).map Grid.toRows)
private def box27029_12_gram22_right : Option (Grid 12) := box27029_12_gram22_rightRows.map Grid.ofRows
private theorem box27029_12_gram22_right_eq : splitChild? row27029Orientation.signs box27029_12_gram22_run0 0 0 1 11 (94010343105805) true = box27029_12_gram22_right := by decide +kernel

private def box27029_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram22_left.bind (run row27029Orientation.signs 32 0xb7a3b78373b873a5a3b4b3a4a4b3b4a3b751a341b431a431a3b871b5ba75a143b4a1b781a481b751a341a4b0a3b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031))).map Grid.toRows)
private def box27029_12_gram23_run0 : Option (Grid 12) := box27029_12_gram23_run0Rows.map Grid.ofRows
private theorem box27029_12_gram23_run0_eq : (box27029_12_gram22_left.bind (run row27029Orientation.signs 32 0xb7a3b78373b873a5a3b4b3a4a4b3b4a3b751a341b431a431a3b871b5ba75a143b4a1b781a481b751a341a4b0a3b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031)) = box27029_12_gram23_run0 := by decide +kernel

private def box27029_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram23_run0.bind (run row27029Orientation.signs 3 0xb7a3b78373b8))).map Grid.toRows)
private def box27029_12_gram23_run32 : Option (Grid 12) := box27029_12_gram23_run32Rows.map Grid.ofRows
private theorem box27029_12_gram23_run32_eq : (box27029_12_gram23_run0.bind (run row27029Orientation.signs 3 0xb7a3b78373b8)) = box27029_12_gram23_run32 := by decide +kernel

private theorem box27029_12_gram23_run : box27029_12_gram22_left.bind (run row27029Orientation.signs 35 0xb7a3b78373b873a5a3b4b3a4a4b3b4a3b751a341b431a431a3b871b5ba75a143b4a1b781a481b751a341a4b0a3b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031) = box27029_12_gram23_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0xb7a3b78373b873a5a3b4b3a4a4b3b4a3b751a341b431a431a3b871b5ba75a143b4a1b781a481b751a341a4b0a3b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031 box27029_12_gram23_run0_eq (box27029_12_gram23_run32_eq)

def box27029_12_gram23 : Tree 12 := .close 35 0xb7a3b78373b873a5a3b4b3a4a4b3b4a3b751a341b431a431a3b871b5ba75a143b4a1b781a481b751a341a4b0a3b8a1b871b5ba7584b381b3a05353b1a0b1b781b751b431b031
private theorem box27029_12_gram23_checked : box27029_12_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram23_run (by decide +kernel)

private def box27029_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram22_right.bind (run row27029Orientation.signs 2 0xa0b1b051))).map Grid.toRows)
private def box27029_12_gram24_run0 : Option (Grid 12) := box27029_12_gram24_run0Rows.map Grid.ofRows
private theorem box27029_12_gram24_run0_eq : (box27029_12_gram22_right.bind (run row27029Orientation.signs 2 0xa0b1b051)) = box27029_12_gram24_run0 := by decide +kernel

private theorem box27029_12_gram24_run : box27029_12_gram22_right.bind (run row27029Orientation.signs 2 0xa0b1b051) = box27029_12_gram24_run0 :=
  box27029_12_gram24_run0_eq

private def box27029_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram24_run0 0 0 3 11 (-88245019178603) false).map Grid.toRows)
private def box27029_12_gram24_left : Option (Grid 12) := box27029_12_gram24_leftRows.map Grid.ofRows
private theorem box27029_12_gram24_left_eq : splitChild? row27029Orientation.signs box27029_12_gram24_run0 0 0 3 11 (-88245019178603) false = box27029_12_gram24_left := by decide +kernel

private def box27029_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram24_run0 0 0 3 11 (-88245019178603) true).map Grid.toRows)
private def box27029_12_gram24_right : Option (Grid 12) := box27029_12_gram24_rightRows.map Grid.ofRows
private theorem box27029_12_gram24_right_eq : splitChild? row27029Orientation.signs box27029_12_gram24_run0 0 0 3 11 (-88245019178603) true = box27029_12_gram24_right := by decide +kernel

private def box27029_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram24_left.bind (run row27029Orientation.signs 12 0xa143a341a1b5a4b3ba43a341a4b0b4a0a3b8b483b043b431))).map Grid.toRows)
private def box27029_12_gram25_run0 : Option (Grid 12) := box27029_12_gram25_run0Rows.map Grid.ofRows
private theorem box27029_12_gram25_run0_eq : (box27029_12_gram24_left.bind (run row27029Orientation.signs 12 0xa143a341a1b5a4b3ba43a341a4b0b4a0a3b8b483b043b431)) = box27029_12_gram25_run0 := by decide +kernel

private theorem box27029_12_gram25_run : box27029_12_gram24_left.bind (run row27029Orientation.signs 12 0xa143a341a1b5a4b3ba43a341a4b0b4a0a3b8b483b043b431) = box27029_12_gram25_run0 :=
  box27029_12_gram25_run0_eq

def box27029_12_gram25 : Tree 12 := .close 12 0xa143a341a1b5a4b3ba43a341a4b0b4a0a3b8b483b043b431
private theorem box27029_12_gram25_checked : box27029_12_gram25.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram25_run (by decide +kernel)

private def box27029_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram24_right.bind (run row27029Orientation.signs 17 0xb1a5a184a4b384b3ba43a143a341b431a431a4b0b4a0a1b881b3a053b04353b1b431))).map Grid.toRows)
private def box27029_12_gram26_run0 : Option (Grid 12) := box27029_12_gram26_run0Rows.map Grid.ofRows
private theorem box27029_12_gram26_run0_eq : (box27029_12_gram24_right.bind (run row27029Orientation.signs 17 0xb1a5a184a4b384b3ba43a143a341b431a431a4b0b4a0a1b881b3a053b04353b1b431)) = box27029_12_gram26_run0 := by decide +kernel

private theorem box27029_12_gram26_run : box27029_12_gram24_right.bind (run row27029Orientation.signs 17 0xb1a5a184a4b384b3ba43a143a341b431a431a4b0b4a0a1b881b3a053b04353b1b431) = box27029_12_gram26_run0 :=
  box27029_12_gram26_run0_eq

def box27029_12_gram26 : Tree 12 := .close 17 0xb1a5a184a4b384b3ba43a143a341b431a431a4b0b4a0a1b881b3a053b04353b1b431
private theorem box27029_12_gram26_checked : box27029_12_gram26.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram26_run (by decide +kernel)

def box27029_12_gram24 : Tree 12 := .split 2 0xa0b1b051 3 11 (-88245019178603) box27029_12_gram25 box27029_12_gram26
private theorem box27029_12_gram24_checked : box27029_12_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram24_run box27029_12_gram24_left_eq box27029_12_gram24_right_eq box27029_12_gram25_checked box27029_12_gram26_checked

def box27029_12_gram22 : Tree 12 := .split 3 0xa053a3b8b483 1 11 (94010343105805) box27029_12_gram23 box27029_12_gram24
private theorem box27029_12_gram22_checked : box27029_12_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram22_run box27029_12_gram22_left_eq box27029_12_gram22_right_eq box27029_12_gram23_checked box27029_12_gram24_checked

private def box27029_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram21_right.bind (run row27029Orientation.signs 19 0x64a9a4b3a341b431b031b043b4a1a451ba75a175b75171b5b781b451543181b3b25353b1b431))).map Grid.toRows)
private def box27029_12_gram27_run0 : Option (Grid 12) := box27029_12_gram27_run0Rows.map Grid.ofRows
private theorem box27029_12_gram27_run0_eq : (box27029_12_gram21_right.bind (run row27029Orientation.signs 19 0x64a9a4b3a341b431b031b043b4a1a451ba75a175b75171b5b781b451543181b3b25353b1b431)) = box27029_12_gram27_run0 := by decide +kernel

private theorem box27029_12_gram27_run : box27029_12_gram21_right.bind (run row27029Orientation.signs 19 0x64a9a4b3a341b431b031b043b4a1a451ba75a175b75171b5b781b451543181b3b25353b1b431) = box27029_12_gram27_run0 :=
  box27029_12_gram27_run0_eq

private def box27029_12_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram27_run0 0 0 1 11 (94010343105805) false).map Grid.toRows)
private def box27029_12_gram27_left : Option (Grid 12) := box27029_12_gram27_leftRows.map Grid.ofRows
private theorem box27029_12_gram27_left_eq : splitChild? row27029Orientation.signs box27029_12_gram27_run0 0 0 1 11 (94010343105805) false = box27029_12_gram27_left := by decide +kernel

private def box27029_12_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram27_run0 0 0 1 11 (94010343105805) true).map Grid.toRows)
private def box27029_12_gram27_right : Option (Grid 12) := box27029_12_gram27_rightRows.map Grid.ofRows
private theorem box27029_12_gram27_right_eq : splitChild? row27029Orientation.signs box27029_12_gram27_run0 0 0 1 11 (94010343105805) true = box27029_12_gram27_right := by decide +kernel

private def box27029_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram27_left.bind (run row27029Orientation.signs 32 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354a6b3a4b395a392539043b781b7514251502121b05410b210321095baa3b871b5ba7593b463b481b3605254b1a3b153b150b1b781b751b251b431b031502121b0))).map Grid.toRows)
private def box27029_12_gram28_run0 : Option (Grid 12) := box27029_12_gram28_run0Rows.map Grid.ofRows
private theorem box27029_12_gram28_run0_eq : (box27029_12_gram27_left.bind (run row27029Orientation.signs 32 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354a6b3a4b395a392539043b781b7514251502121b05410b210321095baa3b871b5ba7593b463b481b3605254b1a3b153b150b1b781b751b251b431b031502121b0)) = box27029_12_gram28_run0 := by decide +kernel

private def box27029_12_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram28_run0.bind (run row27029Orientation.signs 26 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354))).map Grid.toRows)
private def box27029_12_gram28_run32 : Option (Grid 12) := box27029_12_gram28_run32Rows.map Grid.ofRows
private theorem box27029_12_gram28_run32_eq : (box27029_12_gram28_run0.bind (run row27029Orientation.signs 26 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354)) = box27029_12_gram28_run32 := by decide +kernel

private theorem box27029_12_gram28_run : box27029_12_gram27_left.bind (run row27029Orientation.signs 58 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354a6b3a4b395a392539043b781b7514251502121b05410b210321095baa3b871b5ba7593b463b481b3605254b1a3b153b150b1b781b751b251b431b031502121b0) = box27029_12_gram28_run32 :=
  run_from_eq row27029Orientation.signs 32 26 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354a6b3a4b395a392539043b781b7514251502121b05410b210321095baa3b871b5ba7593b463b481b3605254b1a3b153b150b1b781b751b251b431b031502121b0 box27029_12_gram28_run0_eq (box27029_12_gram28_run32_eq)

def box27029_12_gram28 : Tree 12 := .close 58 0x95424231542195402140423042a992b690b6329560b49054b9a395a392539352a2b1a34142315410321064a9a3b8ba75a1759354a6b3a4b395a392539043b781b7514251502121b05410b210321095baa3b871b5ba7593b463b481b3605254b1a3b153b150b1b781b751b251b431b031502121b0
private theorem box27029_12_gram28_checked : box27029_12_gram28.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram27_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram28_run (by decide +kernel)

private def box27029_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram27_right.bind (run row27029Orientation.signs 32 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b873a5ba75a175a3b495a4a4b3b7533210a3b871b574a573a5ba75a3b4b78121b0541064a9a4b871b5ba7593b484b381b3b253605254b153b150b1b781b431b031))).map Grid.toRows)
private def box27029_12_gram29_run0 : Option (Grid 12) := box27029_12_gram29_run0Rows.map Grid.ofRows
private theorem box27029_12_gram29_run0_eq : (box27029_12_gram27_right.bind (run row27029Orientation.signs 32 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b873a5ba75a175a3b495a4a4b3b7533210a3b871b574a573a5ba75a3b4b78121b0541064a9a4b871b5ba7593b484b381b3b253605254b153b150b1b781b431b031)) = box27029_12_gram29_run0 := by decide +kernel

private def box27029_12_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram29_run0.bind (run row27029Orientation.signs 32 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b8))).map Grid.toRows)
private def box27029_12_gram29_run32 : Option (Grid 12) := box27029_12_gram29_run32Rows.map Grid.ofRows
private theorem box27029_12_gram29_run32_eq : (box27029_12_gram29_run0.bind (run row27029Orientation.signs 32 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b8)) = box27029_12_gram29_run32 := by decide +kernel

private def box27029_12_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram29_run32.bind (run row27029Orientation.signs 30 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b7539253))).map Grid.toRows)
private def box27029_12_gram29_run64 : Option (Grid 12) := box27029_12_gram29_run64Rows.map Grid.ofRows
private theorem box27029_12_gram29_run64_eq : (box27029_12_gram29_run32.bind (run row27029Orientation.signs 30 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b7539253)) = box27029_12_gram29_run64 := by decide +kernel

private theorem box27029_12_gram29_run : box27029_12_gram27_right.bind (run row27029Orientation.signs 94 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b873a5ba75a175a3b495a4a4b3b7533210a3b871b574a573a5ba75a3b4b78121b0541064a9a4b871b5ba7593b484b381b3b253605254b153b150b1b781b431b031) = box27029_12_gram29_run64 :=
  run_from_eq row27029Orientation.signs 32 62 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b873a5ba75a175a3b495a4a4b3b7533210a3b871b574a573a5ba75a3b4b78121b0541064a9a4b871b5ba7593b484b381b3b253605254b153b150b1b781b431b031 box27029_12_gram29_run0_eq (run_from_eq row27029Orientation.signs 32 30 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b8 box27029_12_gram29_run32_eq (box27029_12_gram29_run64_eq))

def box27029_12_gram29 : Tree 12 := .close 94 0x905454a35471a451745153415041549074baa3b890b671b5ba75a394a4b374b3b9a395a3b783b7539043935273b873a5ba7593a4a39495a3b75392539352321093a49054a4b395a392539062935221b0a3b8b29673a5ba75a3b460b493a4a4b3b9a395a3b953b753925373a5ba75a3b493a49354a4b395a3b753a3b873a5ba75a175a3b495a4a4b3b7533210a3b871b574a573a5ba75a3b4b78121b0541064a9a4b871b5ba7593b484b381b3b253605254b153b150b1b781b431b031
private theorem box27029_12_gram29_checked : box27029_12_gram29.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram27_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram29_run (by decide +kernel)

def box27029_12_gram27 : Tree 12 := .split 19 0x64a9a4b3a341b431b031b043b4a1a451ba75a175b75171b5b781b451543181b3b25353b1b431 1 11 (94010343105805) box27029_12_gram28 box27029_12_gram29
private theorem box27029_12_gram27_checked : box27029_12_gram27.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram21_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram27_run box27029_12_gram27_left_eq box27029_12_gram27_right_eq box27029_12_gram28_checked box27029_12_gram29_checked

def box27029_12_gram21 : Tree 12 := .split 2 0xa051a1b5 3 11 (-79436896650868) box27029_12_gram22 box27029_12_gram27
private theorem box27029_12_gram21_checked : box27029_12_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram20_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram21_run box27029_12_gram21_left_eq box27029_12_gram21_right_eq box27029_12_gram22_checked box27029_12_gram27_checked

private def box27029_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram20_right.bind (run row27029Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27029_12_gram30_run0 : Option (Grid 12) := box27029_12_gram30_run0Rows.map Grid.ofRows
private theorem box27029_12_gram30_run0_eq : (box27029_12_gram20_right.bind (run row27029Orientation.signs 1 0xb051)) = box27029_12_gram30_run0 := by decide +kernel

private theorem box27029_12_gram30_run : box27029_12_gram20_right.bind (run row27029Orientation.signs 1 0xb051) = box27029_12_gram30_run0 :=
  box27029_12_gram30_run0_eq

private def box27029_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram30_run0 0 0 3 11 (-79436896650868) false).map Grid.toRows)
private def box27029_12_gram30_left : Option (Grid 12) := box27029_12_gram30_leftRows.map Grid.ofRows
private theorem box27029_12_gram30_left_eq : splitChild? row27029Orientation.signs box27029_12_gram30_run0 0 0 3 11 (-79436896650868) false = box27029_12_gram30_left := by decide +kernel

private def box27029_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram30_run0 0 0 3 11 (-79436896650868) true).map Grid.toRows)
private def box27029_12_gram30_right : Option (Grid 12) := box27029_12_gram30_rightRows.map Grid.ofRows
private theorem box27029_12_gram30_right_eq : splitChild? row27029Orientation.signs box27029_12_gram30_run0 0 0 3 11 (-79436896650868) true = box27029_12_gram30_right := by decide +kernel

private def box27029_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram30_left.bind (run row27029Orientation.signs 9 0xa4b0a053a051a3b8b483b04350b1b431b031))).map Grid.toRows)
private def box27029_12_gram31_run0 : Option (Grid 12) := box27029_12_gram31_run0Rows.map Grid.ofRows
private theorem box27029_12_gram31_run0_eq : (box27029_12_gram30_left.bind (run row27029Orientation.signs 9 0xa4b0a053a051a3b8b483b04350b1b431b031)) = box27029_12_gram31_run0 := by decide +kernel

private theorem box27029_12_gram31_run : box27029_12_gram30_left.bind (run row27029Orientation.signs 9 0xa4b0a053a051a3b8b483b04350b1b431b031) = box27029_12_gram31_run0 :=
  box27029_12_gram31_run0_eq

private def box27029_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram31_run0 0 0 1 11 (114843107982684) false).map Grid.toRows)
private def box27029_12_gram31_left : Option (Grid 12) := box27029_12_gram31_leftRows.map Grid.ofRows
private theorem box27029_12_gram31_left_eq : splitChild? row27029Orientation.signs box27029_12_gram31_run0 0 0 1 11 (114843107982684) false = box27029_12_gram31_left := by decide +kernel

private def box27029_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram31_run0 0 0 1 11 (114843107982684) true).map Grid.toRows)
private def box27029_12_gram31_right : Option (Grid 12) := box27029_12_gram31_rightRows.map Grid.ofRows
private theorem box27029_12_gram31_right_eq : splitChild? row27029Orientation.signs box27029_12_gram31_run0 0 0 1 11 (114843107982684) true = box27029_12_gram31_right := by decide +kernel

private def box27029_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram31_left.bind (run row27029Orientation.signs 12 0xa4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b4b431b031))).map Grid.toRows)
private def box27029_12_gram32_run0 : Option (Grid 12) := box27029_12_gram32_run0Rows.map Grid.ofRows
private theorem box27029_12_gram32_run0_eq : (box27029_12_gram31_left.bind (run row27029Orientation.signs 12 0xa4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b4b431b031)) = box27029_12_gram32_run0 := by decide +kernel

private theorem box27029_12_gram32_run : box27029_12_gram31_left.bind (run row27029Orientation.signs 12 0xa4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b4b431b031) = box27029_12_gram32_run0 :=
  box27029_12_gram32_run0_eq

private def box27029_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram32_run0 0 0 3 11 (-88245019178603) false).map Grid.toRows)
private def box27029_12_gram32_left : Option (Grid 12) := box27029_12_gram32_leftRows.map Grid.ofRows
private theorem box27029_12_gram32_left_eq : splitChild? row27029Orientation.signs box27029_12_gram32_run0 0 0 3 11 (-88245019178603) false = box27029_12_gram32_left := by decide +kernel

private def box27029_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram32_run0 0 0 3 11 (-88245019178603) true).map Grid.toRows)
private def box27029_12_gram32_right : Option (Grid 12) := box27029_12_gram32_rightRows.map Grid.ofRows
private theorem box27029_12_gram32_right_eq : splitChild? row27029Orientation.signs box27029_12_gram32_run0 0 0 3 11 (-88245019178603) true = box27029_12_gram32_right := by decide +kernel

private def box27029_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram32_left.bind (run row27029Orientation.signs 5 0xa341a3b8a1b5ba43b431))).map Grid.toRows)
private def box27029_12_gram33_run0 : Option (Grid 12) := box27029_12_gram33_run0Rows.map Grid.ofRows
private theorem box27029_12_gram33_run0_eq : (box27029_12_gram32_left.bind (run row27029Orientation.signs 5 0xa341a3b8a1b5ba43b431)) = box27029_12_gram33_run0 := by decide +kernel

private theorem box27029_12_gram33_run : box27029_12_gram32_left.bind (run row27029Orientation.signs 5 0xa341a3b8a1b5ba43b431) = box27029_12_gram33_run0 :=
  box27029_12_gram33_run0_eq

def box27029_12_gram33 : Tree 12 := .close 5 0xa341a3b8a1b5ba43b431
private theorem box27029_12_gram33_checked : box27029_12_gram33.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram32_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram33_run (by decide +kernel)

private def box27029_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram32_right.bind (run row27029Orientation.signs 6 0xa341a3b8a1b5ba43a341b431))).map Grid.toRows)
private def box27029_12_gram34_run0 : Option (Grid 12) := box27029_12_gram34_run0Rows.map Grid.ofRows
private theorem box27029_12_gram34_run0_eq : (box27029_12_gram32_right.bind (run row27029Orientation.signs 6 0xa341a3b8a1b5ba43a341b431)) = box27029_12_gram34_run0 := by decide +kernel

private theorem box27029_12_gram34_run : box27029_12_gram32_right.bind (run row27029Orientation.signs 6 0xa341a3b8a1b5ba43a341b431) = box27029_12_gram34_run0 :=
  box27029_12_gram34_run0_eq

def box27029_12_gram34 : Tree 12 := .close 6 0xa341a3b8a1b5ba43a341b431
private theorem box27029_12_gram34_checked : box27029_12_gram34.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram32_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram34_run (by decide +kernel)

def box27029_12_gram32 : Tree 12 := .split 12 0xa4b3a341a4b3a341a4b3a341a4b0b4a0a1b5a0b4b431b031 3 11 (-88245019178603) box27029_12_gram33 box27029_12_gram34
private theorem box27029_12_gram32_checked : box27029_12_gram32.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram32_run box27029_12_gram32_left_eq box27029_12_gram32_right_eq box27029_12_gram33_checked box27029_12_gram34_checked

private def box27029_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram31_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031))).map Grid.toRows)
private def box27029_12_gram35_run0 : Option (Grid 12) := box27029_12_gram35_run0Rows.map Grid.ofRows
private theorem box27029_12_gram35_run0_eq : (box27029_12_gram31_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031)) = box27029_12_gram35_run0 := by decide +kernel

private theorem box27029_12_gram35_run : box27029_12_gram31_right.bind (run row27029Orientation.signs 8 0xba43a341a4b0b4a0a140a0b4b431b031) = box27029_12_gram35_run0 :=
  box27029_12_gram35_run0_eq

def box27029_12_gram35 : Tree 12 := .close 8 0xba43a341a4b0b4a0a140a0b4b431b031
private theorem box27029_12_gram35_checked : box27029_12_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram35_run (by decide +kernel)

def box27029_12_gram31 : Tree 12 := .split 9 0xa4b0a053a051a3b8b483b04350b1b431b031 1 11 (114843107982684) box27029_12_gram32 box27029_12_gram35
private theorem box27029_12_gram31_checked : box27029_12_gram31.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram31_run box27029_12_gram31_left_eq box27029_12_gram31_right_eq box27029_12_gram32_checked box27029_12_gram35_checked

private def box27029_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram30_right.bind (run row27029Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27029_12_gram36_run0 : Option (Grid 12) := box27029_12_gram36_run0Rows.map Grid.ofRows
private theorem box27029_12_gram36_run0_eq : (box27029_12_gram30_right.bind (run row27029Orientation.signs 1 0xa051)) = box27029_12_gram36_run0 := by decide +kernel

private theorem box27029_12_gram36_run : box27029_12_gram30_right.bind (run row27029Orientation.signs 1 0xa051) = box27029_12_gram36_run0 :=
  box27029_12_gram36_run0_eq

private def box27029_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram36_run0 0 0 1 11 (114843107982684) false).map Grid.toRows)
private def box27029_12_gram36_left : Option (Grid 12) := box27029_12_gram36_leftRows.map Grid.ofRows
private theorem box27029_12_gram36_left_eq : splitChild? row27029Orientation.signs box27029_12_gram36_run0 0 0 1 11 (114843107982684) false = box27029_12_gram36_left := by decide +kernel

private def box27029_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram36_run0 0 0 1 11 (114843107982684) true).map Grid.toRows)
private def box27029_12_gram36_right : Option (Grid 12) := box27029_12_gram36_rightRows.map Grid.ofRows
private theorem box27029_12_gram36_right_eq : splitChild? row27029Orientation.signs box27029_12_gram36_run0 0 0 1 11 (114843107982684) true = box27029_12_gram36_right := by decide +kernel

private def box27029_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram36_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b05353b150b1b451b031))).map Grid.toRows)
private def box27029_12_gram37_run0 : Option (Grid 12) := box27029_12_gram37_run0Rows.map Grid.ofRows
private theorem box27029_12_gram37_run0_eq : (box27029_12_gram36_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b05353b150b1b451b031)) = box27029_12_gram37_run0 := by decide +kernel

private theorem box27029_12_gram37_run : box27029_12_gram36_left.bind (run row27029Orientation.signs 10 0xa341a4b884b3b431b410b05353b150b1b451b031) = box27029_12_gram37_run0 :=
  box27029_12_gram37_run0_eq

private def box27029_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram37_run0 0 0 3 11 (-70628774123133) false).map Grid.toRows)
private def box27029_12_gram37_left : Option (Grid 12) := box27029_12_gram37_leftRows.map Grid.ofRows
private theorem box27029_12_gram37_left_eq : splitChild? row27029Orientation.signs box27029_12_gram37_run0 0 0 3 11 (-70628774123133) false = box27029_12_gram37_left := by decide +kernel

private def box27029_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram37_run0 0 0 3 11 (-70628774123133) true).map Grid.toRows)
private def box27029_12_gram37_right : Option (Grid 12) := box27029_12_gram37_rightRows.map Grid.ofRows
private theorem box27029_12_gram37_right_eq : splitChild? row27029Orientation.signs box27029_12_gram37_run0 0 0 3 11 (-70628774123133) true = box27029_12_gram37_right := by decide +kernel

private def box27029_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram37_left.bind (run row27029Orientation.signs 5 0xba83ba43a3b8a3b4b431))).map Grid.toRows)
private def box27029_12_gram38_run0 : Option (Grid 12) := box27029_12_gram38_run0Rows.map Grid.ofRows
private theorem box27029_12_gram38_run0_eq : (box27029_12_gram37_left.bind (run row27029Orientation.signs 5 0xba83ba43a3b8a3b4b431)) = box27029_12_gram38_run0 := by decide +kernel

private theorem box27029_12_gram38_run : box27029_12_gram37_left.bind (run row27029Orientation.signs 5 0xba83ba43a3b8a3b4b431) = box27029_12_gram38_run0 :=
  box27029_12_gram38_run0_eq

def box27029_12_gram38 : Tree 12 := .close 5 0xba83ba43a3b8a3b4b431
private theorem box27029_12_gram38_checked : box27029_12_gram38.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram38_run (by decide +kernel)

private def box27029_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram37_right.bind (run row27029Orientation.signs 32 0xa084a8b3a4b38473a053ba43a0438043a072703184ba74baa4b874b8a3b873b871b573a5ba75a875a3b485b3b7837083ba53b753a2538043853173a5a3b484b381b353b1b431))).map Grid.toRows)
private def box27029_12_gram39_run0 : Option (Grid 12) := box27029_12_gram39_run0Rows.map Grid.ofRows
private theorem box27029_12_gram39_run0_eq : (box27029_12_gram37_right.bind (run row27029Orientation.signs 32 0xa084a8b3a4b38473a053ba43a0438043a072703184ba74baa4b874b8a3b873b871b573a5ba75a875a3b485b3b7837083ba53b753a2538043853173a5a3b484b381b353b1b431)) = box27029_12_gram39_run0 := by decide +kernel

private def box27029_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram39_run0.bind (run row27029Orientation.signs 3 0xa084a8b3a4b3))).map Grid.toRows)
private def box27029_12_gram39_run32 : Option (Grid 12) := box27029_12_gram39_run32Rows.map Grid.ofRows
private theorem box27029_12_gram39_run32_eq : (box27029_12_gram39_run0.bind (run row27029Orientation.signs 3 0xa084a8b3a4b3)) = box27029_12_gram39_run32 := by decide +kernel

private theorem box27029_12_gram39_run : box27029_12_gram37_right.bind (run row27029Orientation.signs 35 0xa084a8b3a4b38473a053ba43a0438043a072703184ba74baa4b874b8a3b873b871b573a5ba75a875a3b485b3b7837083ba53b753a2538043853173a5a3b484b381b353b1b431) = box27029_12_gram39_run32 :=
  run_from_eq row27029Orientation.signs 32 3 0xa084a8b3a4b38473a053ba43a0438043a072703184ba74baa4b874b8a3b873b871b573a5ba75a875a3b485b3b7837083ba53b753a2538043853173a5a3b484b381b353b1b431 box27029_12_gram39_run0_eq (box27029_12_gram39_run32_eq)

def box27029_12_gram39 : Tree 12 := .close 35 0xa084a8b3a4b38473a053ba43a0438043a072703184ba74baa4b874b8a3b873b871b573a5ba75a875a3b485b3b7837083ba53b753a2538043853173a5a3b484b381b353b1b431
private theorem box27029_12_gram39_checked : box27029_12_gram39.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram39_run (by decide +kernel)

def box27029_12_gram37 : Tree 12 := .split 10 0xa341a4b884b3b431b410b05353b150b1b451b031 3 11 (-70628774123133) box27029_12_gram38 box27029_12_gram39
private theorem box27029_12_gram37_checked : box27029_12_gram37.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram37_run box27029_12_gram37_left_eq box27029_12_gram37_right_eq box27029_12_gram38_checked box27029_12_gram39_checked

private def box27029_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram36_right.bind (run row27029Orientation.signs 7 0xb4515410a0b150b1b781b051b031))).map Grid.toRows)
private def box27029_12_gram40_run0 : Option (Grid 12) := box27029_12_gram40_run0Rows.map Grid.ofRows
private theorem box27029_12_gram40_run0_eq : (box27029_12_gram36_right.bind (run row27029Orientation.signs 7 0xb4515410a0b150b1b781b051b031)) = box27029_12_gram40_run0 := by decide +kernel

private theorem box27029_12_gram40_run : box27029_12_gram36_right.bind (run row27029Orientation.signs 7 0xb4515410a0b150b1b781b051b031) = box27029_12_gram40_run0 :=
  box27029_12_gram40_run0_eq

private def box27029_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram40_run0 0 0 3 11 (-70628774123133) false).map Grid.toRows)
private def box27029_12_gram40_left : Option (Grid 12) := box27029_12_gram40_leftRows.map Grid.ofRows
private theorem box27029_12_gram40_left_eq : splitChild? row27029Orientation.signs box27029_12_gram40_run0 0 0 3 11 (-70628774123133) false = box27029_12_gram40_left := by decide +kernel

private def box27029_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_12_gram40_run0 0 0 3 11 (-70628774123133) true).map Grid.toRows)
private def box27029_12_gram40_right : Option (Grid 12) := box27029_12_gram40_rightRows.map Grid.ofRows
private theorem box27029_12_gram40_right_eq : splitChild? row27029Orientation.signs box27029_12_gram40_run0 0 0 3 11 (-70628774123133) true = box27029_12_gram40_right := by decide +kernel

private def box27029_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram40_left.bind (run row27029Orientation.signs 25 0xa043a072a471a34174317031a3b873b8a2b773b5a1b571b5b7a574a5a4b3ba43b451a4b05410a3b8a0b4b04350b1b431b031))).map Grid.toRows)
private def box27029_12_gram41_run0 : Option (Grid 12) := box27029_12_gram41_run0Rows.map Grid.ofRows
private theorem box27029_12_gram41_run0_eq : (box27029_12_gram40_left.bind (run row27029Orientation.signs 25 0xa043a072a471a34174317031a3b873b8a2b773b5a1b571b5b7a574a5a4b3ba43b451a4b05410a3b8a0b4b04350b1b431b031)) = box27029_12_gram41_run0 := by decide +kernel

private theorem box27029_12_gram41_run : box27029_12_gram40_left.bind (run row27029Orientation.signs 25 0xa043a072a471a34174317031a3b873b8a2b773b5a1b571b5b7a574a5a4b3ba43b451a4b05410a3b8a0b4b04350b1b431b031) = box27029_12_gram41_run0 :=
  box27029_12_gram41_run0_eq

def box27029_12_gram41 : Tree 12 := .close 25 0xa043a072a471a34174317031a3b873b8a2b773b5a1b571b5b7a574a5a4b3ba43b451a4b05410a3b8a0b4b04350b1b431b031
private theorem box27029_12_gram41_checked : box27029_12_gram41.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram41_run (by decide +kernel)

private def box27029_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram40_right.bind (run row27029Orientation.signs 10 0xb7a5b783ba4373a5a3b4a4b8a3b884b353b1b431))).map Grid.toRows)
private def box27029_12_gram42_run0 : Option (Grid 12) := box27029_12_gram42_run0Rows.map Grid.ofRows
private theorem box27029_12_gram42_run0_eq : (box27029_12_gram40_right.bind (run row27029Orientation.signs 10 0xb7a5b783ba4373a5a3b4a4b8a3b884b353b1b431)) = box27029_12_gram42_run0 := by decide +kernel

private theorem box27029_12_gram42_run : box27029_12_gram40_right.bind (run row27029Orientation.signs 10 0xb7a5b783ba4373a5a3b4a4b8a3b884b353b1b431) = box27029_12_gram42_run0 :=
  box27029_12_gram42_run0_eq

def box27029_12_gram42 : Tree 12 := .close 10 0xb7a5b783ba4373a5a3b4a4b8a3b884b353b1b431
private theorem box27029_12_gram42_checked : box27029_12_gram42.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box27029_12_gram42_run (by decide +kernel)

def box27029_12_gram40 : Tree 12 := .split 7 0xb4515410a0b150b1b781b051b031 3 11 (-70628774123133) box27029_12_gram41 box27029_12_gram42
private theorem box27029_12_gram40_checked : box27029_12_gram40.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram36_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram40_run box27029_12_gram40_left_eq box27029_12_gram40_right_eq box27029_12_gram41_checked box27029_12_gram42_checked

def box27029_12_gram36 : Tree 12 := .split 1 0xa051 1 11 (114843107982684) box27029_12_gram37 box27029_12_gram40
private theorem box27029_12_gram36_checked : box27029_12_gram36.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram36_run box27029_12_gram36_left_eq box27029_12_gram36_right_eq box27029_12_gram37_checked box27029_12_gram40_checked

def box27029_12_gram30 : Tree 12 := .split 1 0xb051 3 11 (-79436896650868) box27029_12_gram31 box27029_12_gram36
private theorem box27029_12_gram30_checked : box27029_12_gram30.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram20_right = true :=
  Tree.checkToFrom_split_eq box27029_12_gram30_run box27029_12_gram30_left_eq box27029_12_gram30_right_eq box27029_12_gram31_checked box27029_12_gram36_checked

def box27029_12_gram20 : Tree 12 := .split 2 0xa053a3b8 1 11 (104426725544245) box27029_12_gram21 box27029_12_gram30
theorem box27029_12_gram20_checked : box27029_12_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram19_left = true :=
  Tree.checkToFrom_split_eq box27029_12_gram20_run box27029_12_gram20_left_eq box27029_12_gram20_right_eq box27029_12_gram21_checked box27029_12_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
