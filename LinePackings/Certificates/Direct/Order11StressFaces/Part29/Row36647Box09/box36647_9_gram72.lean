module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564))).map Grid.toRows)
private def box36647_9_gram72_run0 : Option (Grid 11) := box36647_9_gram72_run0Rows.map Grid.ofRows
private theorem box36647_9_gram72_run0_eq : (box36647_9_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564)) = box36647_9_gram72_run0 := by decide +kernel

private theorem box36647_9_gram72_run : box36647_9_gram4_right.bind (run row36647Orientation.signs 5 0x21a66194915442a69564) = box36647_9_gram72_run0 :=
  box36647_9_gram72_run0_eq

private def box36647_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram72_run0 0 0 5 6 (47626367285479) false).map Grid.toRows)
private def box36647_9_gram72_left : Option (Grid 11) := box36647_9_gram72_leftRows.map Grid.ofRows
private theorem box36647_9_gram72_left_eq : splitChild? row36647Orientation.signs box36647_9_gram72_run0 0 0 5 6 (47626367285479) false = box36647_9_gram72_left := by decide +kernel

private def box36647_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram72_run0 0 0 5 6 (47626367285479) true).map Grid.toRows)
private def box36647_9_gram72_right : Option (Grid 11) := box36647_9_gram72_rightRows.map Grid.ofRows
private theorem box36647_9_gram72_right_eq : splitChild? row36647Orientation.signs box36647_9_gram72_run0 0 0 5 6 (47626367285479) true = box36647_9_gram72_right := by decide +kernel

private def box36647_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram72_left.bind (run row36647Orientation.signs 8 0x321086a5a26565a231203210a265312032108564312086a521656194915465a261a5a26595648564))).map Grid.toRows)
private def box36647_9_gram73_run0 : Option (Grid 11) := box36647_9_gram73_run0Rows.map Grid.ofRows
private theorem box36647_9_gram73_run0_eq : (box36647_9_gram72_left.bind (run row36647Orientation.signs 8 0x321086a5a26565a231203210a265312032108564312086a521656194915465a261a5a26595648564)) = box36647_9_gram73_run0 := by decide +kernel

private def box36647_9_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram73_run0.bind (run row36647Orientation.signs 8 0x321086a5a26565a231203210a265312032108564312086a5))).map Grid.toRows)
private def box36647_9_gram73_run8 : Option (Grid 11) := box36647_9_gram73_run8Rows.map Grid.ofRows
private theorem box36647_9_gram73_run8_eq : (box36647_9_gram73_run0.bind (run row36647Orientation.signs 8 0x321086a5a26565a231203210a265312032108564312086a5)) = box36647_9_gram73_run8 := by decide +kernel

private def box36647_9_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram73_run8.bind (run row36647Orientation.signs 4 0x321086a5a26565a2))).map Grid.toRows)
private def box36647_9_gram73_run16 : Option (Grid 11) := box36647_9_gram73_run16Rows.map Grid.ofRows
private theorem box36647_9_gram73_run16_eq : (box36647_9_gram73_run8.bind (run row36647Orientation.signs 4 0x321086a5a26565a2)) = box36647_9_gram73_run16 := by decide +kernel

private theorem box36647_9_gram73_run : box36647_9_gram72_left.bind (run row36647Orientation.signs 20 0x321086a5a26565a231203210a265312032108564312086a521656194915465a261a5a26595648564) = box36647_9_gram73_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x321086a5a26565a231203210a265312032108564312086a521656194915465a261a5a26595648564 box36647_9_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x321086a5a26565a231203210a265312032108564312086a5 box36647_9_gram73_run8_eq (box36647_9_gram73_run16_eq))

private def box36647_9_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram73_run16 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram73_left : Option (Grid 11) := box36647_9_gram73_leftRows.map Grid.ofRows
private theorem box36647_9_gram73_left_eq : splitChild? row36647Orientation.signs box36647_9_gram73_run16 0 0 4 6 (-123071375937893) false = box36647_9_gram73_left := by decide +kernel

private def box36647_9_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram73_run16 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram73_right : Option (Grid 11) := box36647_9_gram73_rightRows.map Grid.ofRows
private theorem box36647_9_gram73_right_eq : splitChild? row36647Orientation.signs box36647_9_gram73_run16 0 0 4 6 (-123071375937893) true = box36647_9_gram73_right := by decide +kernel

private def box36647_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram73_left.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461925140515021216581946194916465a2))).map Grid.toRows)
private def box36647_9_gram74_run0 : Option (Grid 11) := box36647_9_gram74_run0Rows.map Grid.ofRows
private theorem box36647_9_gram74_run0_eq : (box36647_9_gram73_left.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461925140515021216581946194916465a2)) = box36647_9_gram74_run0 := by decide +kernel

private def box36647_9_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram74_run0.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461))).map Grid.toRows)
private def box36647_9_gram74_run8 : Option (Grid 11) := box36647_9_gram74_run8Rows.map Grid.ofRows
private theorem box36647_9_gram74_run8_eq : (box36647_9_gram74_run0.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461)) = box36647_9_gram74_run8 := by decide +kernel

private def box36647_9_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram74_run8.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286))).map Grid.toRows)
private def box36647_9_gram74_run16 : Option (Grid 11) := box36647_9_gram74_run16Rows.map Grid.ofRows
private theorem box36647_9_gram74_run16_eq : (box36647_9_gram74_run8.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286)) = box36647_9_gram74_run16 := by decide +kernel

private def box36647_9_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram74_run16.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496))).map Grid.toRows)
private def box36647_9_gram74_run24 : Option (Grid 11) := box36647_9_gram74_run24Rows.map Grid.ofRows
private theorem box36647_9_gram74_run24_eq : (box36647_9_gram74_run16.bind (run row36647Orientation.signs 8 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496)) = box36647_9_gram74_run24 := by decide +kernel

private def box36647_9_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram74_run24.bind (run row36647Orientation.signs 8 0x50212150509770838792809290729041928695747254708382738092907240728742))).map Grid.toRows)
private def box36647_9_gram74_run32 : Option (Grid 11) := box36647_9_gram74_run32Rows.map Grid.ofRows
private theorem box36647_9_gram74_run32_eq : (box36647_9_gram74_run24.bind (run row36647Orientation.signs 8 0x50212150509770838792809290729041928695747254708382738092907240728742)) = box36647_9_gram74_run32 := by decide +kernel

private def box36647_9_gram74_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram74_run32.bind (run row36647Orientation.signs 8 0x502121505097708387928092907290419286))).map Grid.toRows)
private def box36647_9_gram74_run40 : Option (Grid 11) := box36647_9_gram74_run40Rows.map Grid.ofRows
private theorem box36647_9_gram74_run40_eq : (box36647_9_gram74_run32.bind (run row36647Orientation.signs 8 0x502121505097708387928092907290419286)) = box36647_9_gram74_run40 := by decide +kernel

private def box36647_9_gram74_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram74_run40.bind (run row36647Orientation.signs 1 0x5021))).map Grid.toRows)
private def box36647_9_gram74_run48 : Option (Grid 11) := box36647_9_gram74_run48Rows.map Grid.ofRows
private theorem box36647_9_gram74_run48_eq : (box36647_9_gram74_run40.bind (run row36647Orientation.signs 1 0x5021)) = box36647_9_gram74_run48 := by decide +kernel

private theorem box36647_9_gram74_run : box36647_9_gram73_left.bind (run row36647Orientation.signs 49 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461925140515021216581946194916465a2) = box36647_9_gram74_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461925140515021216581946194916465a2 box36647_9_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461 box36647_9_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286 box36647_9_gram74_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496 box36647_9_gram74_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x50212150509770838792809290729041928695747254708382738092907240728742 box36647_9_gram74_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x502121505097708387928092907290419286 box36647_9_gram74_run40_eq (box36647_9_gram74_run48_eq))))))

def box36647_9_gram74 : Tree 11 := .close 49 0x5021215050977083879280929072904192869574725470838273809290724072874274967654725470837692809287427496928682a5765476927492856190419286986486a182a542659564856481645461925140515021216581946194916465a2
private theorem box36647_9_gram74_checked : box36647_9_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram73_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram74_run (by decide +kernel)

private def box36647_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram73_right.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a54065986486a160a150a1a021a16521656194856491648164815465a2a062605254615021))).map Grid.toRows)
private def box36647_9_gram75_run0 : Option (Grid 11) := box36647_9_gram75_run0Rows.map Grid.ofRows
private theorem box36647_9_gram75_run0_eq : (box36647_9_gram73_right.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a54065986486a160a150a1a021a16521656194856491648164815465a2a062605254615021)) = box36647_9_gram75_run0 := by decide +kernel

private def box36647_9_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram75_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a54065986486a160a150a1a021a165216561948564))).map Grid.toRows)
private def box36647_9_gram75_run8 : Option (Grid 11) := box36647_9_gram75_run8Rows.map Grid.ofRows
private theorem box36647_9_gram75_run8_eq : (box36647_9_gram75_run0.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a54065986486a160a150a1a021a165216561948564)) = box36647_9_gram75_run8 := by decide +kernel

private def box36647_9_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram75_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864))).map Grid.toRows)
private def box36647_9_gram75_run16 : Option (Grid 11) := box36647_9_gram75_run16Rows.map Grid.ofRows
private theorem box36647_9_gram75_run16_eq : (box36647_9_gram75_run8.bind (run row36647Orientation.signs 8 0x80738792809270929041928682a540659864)) = box36647_9_gram75_run16 := by decide +kernel

private def box36647_9_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram75_run16.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_9_gram75_run24 : Option (Grid 11) := box36647_9_gram75_run24Rows.map Grid.ofRows
private theorem box36647_9_gram75_run24_eq : (box36647_9_gram75_run16.bind (run row36647Orientation.signs 1 0x8073)) = box36647_9_gram75_run24 := by decide +kernel

private theorem box36647_9_gram75_run : box36647_9_gram73_right.bind (run row36647Orientation.signs 25 0x80738792809270929041928682a54065986486a160a150a1a021a16521656194856491648164815465a2a062605254615021) = box36647_9_gram75_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x80738792809270929041928682a54065986486a160a150a1a021a16521656194856491648164815465a2a062605254615021 box36647_9_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x80738792809270929041928682a54065986486a160a150a1a021a165216561948564 box36647_9_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x80738792809270929041928682a540659864 box36647_9_gram75_run16_eq (box36647_9_gram75_run24_eq)))

def box36647_9_gram75 : Tree 11 := .close 25 0x80738792809270929041928682a54065986486a160a150a1a021a16521656194856491648164815465a2a062605254615021
private theorem box36647_9_gram75_checked : box36647_9_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram73_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram75_run (by decide +kernel)

def box36647_9_gram73 : Tree 11 := .split 20 0x321086a5a26565a231203210a265312032108564312086a521656194915465a261a5a26595648564 4 6 (-123071375937893) box36647_9_gram74 box36647_9_gram75
private theorem box36647_9_gram73_checked : box36647_9_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram73_run box36647_9_gram73_left_eq box36647_9_gram73_right_eq box36647_9_gram74_checked box36647_9_gram75_checked

private def box36647_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram72_right.bind (run row36647Orientation.signs 3 0xa45242656152))).map Grid.toRows)
private def box36647_9_gram76_run0 : Option (Grid 11) := box36647_9_gram76_run0Rows.map Grid.ofRows
private theorem box36647_9_gram76_run0_eq : (box36647_9_gram72_right.bind (run row36647Orientation.signs 3 0xa45242656152)) = box36647_9_gram76_run0 := by decide +kernel

private theorem box36647_9_gram76_run : box36647_9_gram72_right.bind (run row36647Orientation.signs 3 0xa45242656152) = box36647_9_gram76_run0 :=
  box36647_9_gram76_run0_eq

private def box36647_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram76_run0 0 0 4 6 (-123071375937893) false).map Grid.toRows)
private def box36647_9_gram76_left : Option (Grid 11) := box36647_9_gram76_leftRows.map Grid.ofRows
private theorem box36647_9_gram76_left_eq : splitChild? row36647Orientation.signs box36647_9_gram76_run0 0 0 4 6 (-123071375937893) false = box36647_9_gram76_left := by decide +kernel

private def box36647_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram76_run0 0 0 4 6 (-123071375937893) true).map Grid.toRows)
private def box36647_9_gram76_right : Option (Grid 11) := box36647_9_gram76_rightRows.map Grid.ofRows
private theorem box36647_9_gram76_right_eq : splitChild? row36647Orientation.signs box36647_9_gram76_run0 0 0 4 6 (-123071375937893) true = box36647_9_gram76_right := by decide +kernel

private def box36647_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram76_left.bind (run row36647Orientation.signs 7 0x8194619491649154619498649564))).map Grid.toRows)
private def box36647_9_gram77_run0 : Option (Grid 11) := box36647_9_gram77_run0Rows.map Grid.ofRows
private theorem box36647_9_gram77_run0_eq : (box36647_9_gram76_left.bind (run row36647Orientation.signs 7 0x8194619491649154619498649564)) = box36647_9_gram77_run0 := by decide +kernel

private theorem box36647_9_gram77_run : box36647_9_gram76_left.bind (run row36647Orientation.signs 7 0x8194619491649154619498649564) = box36647_9_gram77_run0 :=
  box36647_9_gram77_run0_eq

private def box36647_9_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram77_run0 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram77_left : Option (Grid 11) := box36647_9_gram77_leftRows.map Grid.ofRows
private theorem box36647_9_gram77_left_eq : splitChild? row36647Orientation.signs box36647_9_gram77_run0 0 0 5 6 (72774703502950) false = box36647_9_gram77_left := by decide +kernel

private def box36647_9_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram77_run0 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram77_right : Option (Grid 11) := box36647_9_gram77_rightRows.map Grid.ofRows
private theorem box36647_9_gram77_right_eq : splitChild? row36647Orientation.signs box36647_9_gram77_run0 0 0 5 6 (72774703502950) true = box36647_9_gram77_right := by decide +kernel

private def box36647_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram77_left.bind (run row36647Orientation.signs 8 0x86a15021a26542652165916481646152))).map Grid.toRows)
private def box36647_9_gram78_run0 : Option (Grid 11) := box36647_9_gram78_run0Rows.map Grid.ofRows
private theorem box36647_9_gram78_run0_eq : (box36647_9_gram77_left.bind (run row36647Orientation.signs 8 0x86a15021a26542652165916481646152)) = box36647_9_gram78_run0 := by decide +kernel

private theorem box36647_9_gram78_run : box36647_9_gram77_left.bind (run row36647Orientation.signs 8 0x86a15021a26542652165916481646152) = box36647_9_gram78_run0 :=
  box36647_9_gram78_run0_eq

private def box36647_9_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram78_run0 0 0 4 5 (22478031068008) false).map Grid.toRows)
private def box36647_9_gram78_left : Option (Grid 11) := box36647_9_gram78_leftRows.map Grid.ofRows
private theorem box36647_9_gram78_left_eq : splitChild? row36647Orientation.signs box36647_9_gram78_run0 0 0 4 5 (22478031068008) false = box36647_9_gram78_left := by decide +kernel

private def box36647_9_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram78_run0 0 0 4 5 (22478031068008) true).map Grid.toRows)
private def box36647_9_gram78_right : Option (Grid 11) := box36647_9_gram78_rightRows.map Grid.ofRows
private theorem box36647_9_gram78_right_eq : splitChild? row36647Orientation.signs box36647_9_gram78_run0 0 0 4 5 (22478031068008) true = box36647_9_gram78_right := by decide +kernel

private def box36647_9_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram78_left.bind (run row36647Orientation.signs 8 0x749676547254769274967654725474967654749676547496765476927496765492547495a4654265956440519541))).map Grid.toRows)
private def box36647_9_gram79_run0 : Option (Grid 11) := box36647_9_gram79_run0Rows.map Grid.ofRows
private theorem box36647_9_gram79_run0_eq : (box36647_9_gram78_left.bind (run row36647Orientation.signs 8 0x749676547254769274967654725474967654749676547496765476927496765492547495a4654265956440519541)) = box36647_9_gram79_run0 := by decide +kernel

private def box36647_9_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram79_run0.bind (run row36647Orientation.signs 8 0x749676547254769274967654725474967654749676547496765476927496))).map Grid.toRows)
private def box36647_9_gram79_run8 : Option (Grid 11) := box36647_9_gram79_run8Rows.map Grid.ofRows
private theorem box36647_9_gram79_run8_eq : (box36647_9_gram79_run0.bind (run row36647Orientation.signs 8 0x749676547254769274967654725474967654749676547496765476927496)) = box36647_9_gram79_run8 := by decide +kernel

private def box36647_9_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram79_run8.bind (run row36647Orientation.signs 7 0x7496765472547692749676547254))).map Grid.toRows)
private def box36647_9_gram79_run16 : Option (Grid 11) := box36647_9_gram79_run16Rows.map Grid.ofRows
private theorem box36647_9_gram79_run16_eq : (box36647_9_gram79_run8.bind (run row36647Orientation.signs 7 0x7496765472547692749676547254)) = box36647_9_gram79_run16 := by decide +kernel

private theorem box36647_9_gram79_run : box36647_9_gram78_left.bind (run row36647Orientation.signs 23 0x749676547254769274967654725474967654749676547496765476927496765492547495a4654265956440519541) = box36647_9_gram79_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x749676547254769274967654725474967654749676547496765476927496765492547495a4654265956440519541 box36647_9_gram79_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x749676547254769274967654725474967654749676547496765476927496 box36647_9_gram79_run8_eq (box36647_9_gram79_run16_eq))

private def box36647_9_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram79_run16 0 0 4 6 (-135645544046629) false).map Grid.toRows)
private def box36647_9_gram79_left : Option (Grid 11) := box36647_9_gram79_leftRows.map Grid.ofRows
private theorem box36647_9_gram79_left_eq : splitChild? row36647Orientation.signs box36647_9_gram79_run16 0 0 4 6 (-135645544046629) false = box36647_9_gram79_left := by decide +kernel

private def box36647_9_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram79_run16 0 0 4 6 (-135645544046629) true).map Grid.toRows)
private def box36647_9_gram79_right : Option (Grid 11) := box36647_9_gram79_rightRows.map Grid.ofRows
private theorem box36647_9_gram79_right_eq : splitChild? row36647Orientation.signs box36647_9_gram79_run16 0 0 4 6 (-135645544046629) true = box36647_9_gram79_right := by decide +kernel

private def box36647_9_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram79_left.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a96498649564856491648164765472547692))).map Grid.toRows)
private def box36647_9_gram80_run0 : Option (Grid 11) := box36647_9_gram80_run0Rows.map Grid.ofRows
private theorem box36647_9_gram80_run0_eq : (box36647_9_gram79_left.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a96498649564856491648164765472547692)) = box36647_9_gram80_run0 := by decide +kernel

private def box36647_9_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram80_run0.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a964))).map Grid.toRows)
private def box36647_9_gram80_run8 : Option (Grid 11) := box36647_9_gram80_run8Rows.map Grid.ofRows
private theorem box36647_9_gram80_run8_eq : (box36647_9_gram80_run0.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a964)) = box36647_9_gram80_run8 := by decide +kernel

private def box36647_9_gram80_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram80_run8.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a9))).map Grid.toRows)
private def box36647_9_gram80_run16 : Option (Grid 11) := box36647_9_gram80_run16Rows.map Grid.ofRows
private theorem box36647_9_gram80_run16_eq : (box36647_9_gram80_run8.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a9)) = box36647_9_gram80_run16 := by decide +kernel

private def box36647_9_gram80_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram80_run16.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a9649864765472547083))).map Grid.toRows)
private def box36647_9_gram80_run24 : Option (Grid 11) := box36647_9_gram80_run24Rows.map Grid.ofRows
private theorem box36647_9_gram80_run24_eq : (box36647_9_gram80_run16.bind (run row36647Orientation.signs 8 0x521050977083809290728742904182a992a67496a9649864765472547083)) = box36647_9_gram80_run24 := by decide +kernel

private def box36647_9_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram80_run24.bind (run row36647Orientation.signs 7 0x5210509770838092907287429041))).map Grid.toRows)
private def box36647_9_gram80_run32 : Option (Grid 11) := box36647_9_gram80_run32Rows.map Grid.ofRows
private theorem box36647_9_gram80_run32_eq : (box36647_9_gram80_run24.bind (run row36647Orientation.signs 7 0x5210509770838092907287429041)) = box36647_9_gram80_run32 := by decide +kernel

private theorem box36647_9_gram80_run : box36647_9_gram79_left.bind (run row36647Orientation.signs 39 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a96498649564856491648164765472547692) = box36647_9_gram80_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a96498649564856491648164765472547692 box36647_9_gram80_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a964 box36647_9_gram80_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a9 box36647_9_gram80_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x521050977083809290728742904182a992a67496a9649864765472547083 box36647_9_gram80_run24_eq (box36647_9_gram80_run32_eq))))

def box36647_9_gram80 : Tree 11 := .close 39 0x521050977083809290728742904182a992a67496a964986476547254708376928092874286a140519041502182a992a6749682a5a465426521656194a96498649564856491648164765472547692
private theorem box36647_9_gram80_checked : box36647_9_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram80_run (by decide +kernel)

private def box36647_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram79_right.bind (run row36647Orientation.signs 8 0x52105097708387928092904192a682a521656194a9649864956485649164))).map Grid.toRows)
private def box36647_9_gram81_run0 : Option (Grid 11) := box36647_9_gram81_run0Rows.map Grid.ofRows
private theorem box36647_9_gram81_run0_eq : (box36647_9_gram79_right.bind (run row36647Orientation.signs 8 0x52105097708387928092904192a682a521656194a9649864956485649164)) = box36647_9_gram81_run0 := by decide +kernel

private def box36647_9_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram81_run0.bind (run row36647Orientation.signs 7 0x52105097708387928092904192a6))).map Grid.toRows)
private def box36647_9_gram81_run8 : Option (Grid 11) := box36647_9_gram81_run8Rows.map Grid.ofRows
private theorem box36647_9_gram81_run8_eq : (box36647_9_gram81_run0.bind (run row36647Orientation.signs 7 0x52105097708387928092904192a6)) = box36647_9_gram81_run8 := by decide +kernel

private theorem box36647_9_gram81_run : box36647_9_gram79_right.bind (run row36647Orientation.signs 15 0x52105097708387928092904192a682a521656194a9649864956485649164) = box36647_9_gram81_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x52105097708387928092904192a682a521656194a9649864956485649164 box36647_9_gram81_run0_eq (box36647_9_gram81_run8_eq)

def box36647_9_gram81 : Tree 11 := .close 15 0x52105097708387928092904192a682a521656194a9649864956485649164
private theorem box36647_9_gram81_checked : box36647_9_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram81_run (by decide +kernel)

def box36647_9_gram79 : Tree 11 := .split 23 0x749676547254769274967654725474967654749676547496765476927496765492547495a4654265956440519541 4 6 (-135645544046629) box36647_9_gram80 box36647_9_gram81
private theorem box36647_9_gram79_checked : box36647_9_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram78_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram79_run box36647_9_gram79_left_eq box36647_9_gram79_right_eq box36647_9_gram80_checked box36647_9_gram81_checked

private def box36647_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram78_right.bind (run row36647Orientation.signs 8 0x7210715470547083749280928742904182a5986492647254749285614051502142652165926481649254615442519541))).map Grid.toRows)
private def box36647_9_gram82_run0 : Option (Grid 11) := box36647_9_gram82_run0Rows.map Grid.ofRows
private theorem box36647_9_gram82_run0_eq : (box36647_9_gram78_right.bind (run row36647Orientation.signs 8 0x7210715470547083749280928742904182a5986492647254749285614051502142652165926481649254615442519541)) = box36647_9_gram82_run0 := by decide +kernel

private def box36647_9_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram82_run0.bind (run row36647Orientation.signs 8 0x7210715470547083749280928742904182a59864926472547492856140515021))).map Grid.toRows)
private def box36647_9_gram82_run8 : Option (Grid 11) := box36647_9_gram82_run8Rows.map Grid.ofRows
private theorem box36647_9_gram82_run8_eq : (box36647_9_gram82_run0.bind (run row36647Orientation.signs 8 0x7210715470547083749280928742904182a59864926472547492856140515021)) = box36647_9_gram82_run8 := by decide +kernel

private def box36647_9_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram82_run8.bind (run row36647Orientation.signs 8 0x72107154705470837492809287429041))).map Grid.toRows)
private def box36647_9_gram82_run16 : Option (Grid 11) := box36647_9_gram82_run16Rows.map Grid.ofRows
private theorem box36647_9_gram82_run16_eq : (box36647_9_gram82_run8.bind (run row36647Orientation.signs 8 0x72107154705470837492809287429041)) = box36647_9_gram82_run16 := by decide +kernel

private theorem box36647_9_gram82_run : box36647_9_gram78_right.bind (run row36647Orientation.signs 24 0x7210715470547083749280928742904182a5986492647254749285614051502142652165926481649254615442519541) = box36647_9_gram82_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x7210715470547083749280928742904182a5986492647254749285614051502142652165926481649254615442519541 box36647_9_gram82_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x7210715470547083749280928742904182a59864926472547492856140515021 box36647_9_gram82_run8_eq (box36647_9_gram82_run16_eq))

def box36647_9_gram82 : Tree 11 := .close 24 0x7210715470547083749280928742904182a5986492647254749285614051502142652165926481649254615442519541
private theorem box36647_9_gram82_checked : box36647_9_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram78_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram82_run (by decide +kernel)

def box36647_9_gram78 : Tree 11 := .split 8 0x86a15021a26542652165916481646152 4 5 (22478031068008) box36647_9_gram79 box36647_9_gram82
private theorem box36647_9_gram78_checked : box36647_9_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram77_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram78_run box36647_9_gram78_left_eq box36647_9_gram78_right_eq box36647_9_gram79_checked box36647_9_gram82_checked

private def box36647_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram77_right.bind (run row36647Orientation.signs 8 0x86a1816486a15021a265216581646152))).map Grid.toRows)
private def box36647_9_gram83_run0 : Option (Grid 11) := box36647_9_gram83_run0Rows.map Grid.ofRows
private theorem box36647_9_gram83_run0_eq : (box36647_9_gram77_right.bind (run row36647Orientation.signs 8 0x86a1816486a15021a265216581646152)) = box36647_9_gram83_run0 := by decide +kernel

private theorem box36647_9_gram83_run : box36647_9_gram77_right.bind (run row36647Orientation.signs 8 0x86a1816486a15021a265216581646152) = box36647_9_gram83_run0 :=
  box36647_9_gram83_run0_eq

private def box36647_9_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram83_run0 0 0 4 5 (20662247515226) false).map Grid.toRows)
private def box36647_9_gram83_left : Option (Grid 11) := box36647_9_gram83_leftRows.map Grid.ofRows
private theorem box36647_9_gram83_left_eq : splitChild? row36647Orientation.signs box36647_9_gram83_run0 0 0 4 5 (20662247515226) false = box36647_9_gram83_left := by decide +kernel

private def box36647_9_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram83_run0 0 0 4 5 (20662247515226) true).map Grid.toRows)
private def box36647_9_gram83_right : Option (Grid 11) := box36647_9_gram83_rightRows.map Grid.ofRows
private theorem box36647_9_gram83_right_eq : splitChild? row36647Orientation.signs box36647_9_gram83_run0 0 0 4 5 (20662247515226) true = box36647_9_gram83_right := by decide +kernel

private def box36647_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram83_left.bind (run row36647Orientation.signs 5 0x605250616041a4654051))).map Grid.toRows)
private def box36647_9_gram84_run0 : Option (Grid 11) := box36647_9_gram84_run0Rows.map Grid.ofRows
private theorem box36647_9_gram84_run0_eq : (box36647_9_gram83_left.bind (run row36647Orientation.signs 5 0x605250616041a4654051)) = box36647_9_gram84_run0 := by decide +kernel

private theorem box36647_9_gram84_run : box36647_9_gram83_left.bind (run row36647Orientation.signs 5 0x605250616041a4654051) = box36647_9_gram84_run0 :=
  box36647_9_gram84_run0_eq

private def box36647_9_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram84_run0 0 0 4 6 (-135645544046629) false).map Grid.toRows)
private def box36647_9_gram84_left : Option (Grid 11) := box36647_9_gram84_leftRows.map Grid.ofRows
private theorem box36647_9_gram84_left_eq : splitChild? row36647Orientation.signs box36647_9_gram84_run0 0 0 4 6 (-135645544046629) false = box36647_9_gram84_left := by decide +kernel

private def box36647_9_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram84_run0 0 0 4 6 (-135645544046629) true).map Grid.toRows)
private def box36647_9_gram84_right : Option (Grid 11) := box36647_9_gram84_rightRows.map Grid.ofRows
private theorem box36647_9_gram84_right_eq : splitChild? row36647Orientation.signs box36647_9_gram84_run0 0 0 4 6 (-135645544046629) true = box36647_9_gram84_right := by decide +kernel

private def box36647_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram84_left.bind (run row36647Orientation.signs 8 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a1406182a5a465216561949564856491648164))).map Grid.toRows)
private def box36647_9_gram85_run0 : Option (Grid 11) := box36647_9_gram85_run0Rows.map Grid.ofRows
private theorem box36647_9_gram85_run0_eq : (box36647_9_gram84_left.bind (run row36647Orientation.signs 8 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a1406182a5a465216561949564856491648164)) = box36647_9_gram85_run0 := by decide +kernel

private def box36647_9_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram85_run0.bind (run row36647Orientation.signs 8 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a14061))).map Grid.toRows)
private def box36647_9_gram85_run8 : Option (Grid 11) := box36647_9_gram85_run8Rows.map Grid.ofRows
private theorem box36647_9_gram85_run8_eq : (box36647_9_gram85_run0.bind (run row36647Orientation.signs 8 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a14061)) = box36647_9_gram85_run8 := by decide +kernel

private def box36647_9_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram85_run8.bind (run row36647Orientation.signs 8 0x50212150509770838792829080929041406160525097708387928092))).map Grid.toRows)
private def box36647_9_gram85_run16 : Option (Grid 11) := box36647_9_gram85_run16Rows.map Grid.ofRows
private theorem box36647_9_gram85_run16_eq : (box36647_9_gram85_run8.bind (run row36647Orientation.signs 8 0x50212150509770838792829080929041406160525097708387928092)) = box36647_9_gram85_run16 := by decide +kernel

private def box36647_9_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram85_run16.bind (run row36647Orientation.signs 6 0x502121505097708387928290))).map Grid.toRows)
private def box36647_9_gram85_run24 : Option (Grid 11) := box36647_9_gram85_run24Rows.map Grid.ofRows
private theorem box36647_9_gram85_run24_eq : (box36647_9_gram85_run16.bind (run row36647Orientation.signs 6 0x502121505097708387928290)) = box36647_9_gram85_run24 := by decide +kernel

private theorem box36647_9_gram85_run : box36647_9_gram84_left.bind (run row36647Orientation.signs 30 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a1406182a5a465216561949564856491648164) = box36647_9_gram85_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a1406182a5a465216561949564856491648164 box36647_9_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a14061 box36647_9_gram85_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x50212150509770838792829080929041406160525097708387928092 box36647_9_gram85_run16_eq (box36647_9_gram85_run24_eq)))

def box36647_9_gram85 : Tree 11 := .close 30 0x50212150509770838792829080929041406160525097708387928092904182a992a6a9649864506286a1406182a5a465216561949564856491648164
private theorem box36647_9_gram85_checked : box36647_9_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram84_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram85_run (by decide +kernel)

private def box36647_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram84_right.bind (run row36647Orientation.signs 8 0x10626152605221505097708387928092506290416041402192a621a682a542656194a96498649564856491644061))).map Grid.toRows)
private def box36647_9_gram86_run0 : Option (Grid 11) := box36647_9_gram86_run0Rows.map Grid.ofRows
private theorem box36647_9_gram86_run0_eq : (box36647_9_gram84_right.bind (run row36647Orientation.signs 8 0x10626152605221505097708387928092506290416041402192a621a682a542656194a96498649564856491644061)) = box36647_9_gram86_run0 := by decide +kernel

private def box36647_9_gram86_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram86_run0.bind (run row36647Orientation.signs 8 0x10626152605221505097708387928092506290416041402192a621a682a5))).map Grid.toRows)
private def box36647_9_gram86_run8 : Option (Grid 11) := box36647_9_gram86_run8Rows.map Grid.ofRows
private theorem box36647_9_gram86_run8_eq : (box36647_9_gram86_run0.bind (run row36647Orientation.signs 8 0x10626152605221505097708387928092506290416041402192a621a682a5)) = box36647_9_gram86_run8 := by decide +kernel

private def box36647_9_gram86_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram86_run8.bind (run row36647Orientation.signs 7 0x1062615260522150509770838792))).map Grid.toRows)
private def box36647_9_gram86_run16 : Option (Grid 11) := box36647_9_gram86_run16Rows.map Grid.ofRows
private theorem box36647_9_gram86_run16_eq : (box36647_9_gram86_run8.bind (run row36647Orientation.signs 7 0x1062615260522150509770838792)) = box36647_9_gram86_run16 := by decide +kernel

private theorem box36647_9_gram86_run : box36647_9_gram84_right.bind (run row36647Orientation.signs 23 0x10626152605221505097708387928092506290416041402192a621a682a542656194a96498649564856491644061) = box36647_9_gram86_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x10626152605221505097708387928092506290416041402192a621a682a542656194a96498649564856491644061 box36647_9_gram86_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x10626152605221505097708387928092506290416041402192a621a682a5 box36647_9_gram86_run8_eq (box36647_9_gram86_run16_eq))

def box36647_9_gram86 : Tree 11 := .close 23 0x10626152605221505097708387928092506290416041402192a621a682a542656194a96498649564856491644061
private theorem box36647_9_gram86_checked : box36647_9_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram84_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram86_run (by decide +kernel)

def box36647_9_gram84 : Tree 11 := .split 5 0x605250616041a4654051 4 6 (-135645544046629) box36647_9_gram85 box36647_9_gram86
private theorem box36647_9_gram84_checked : box36647_9_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram83_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram84_run box36647_9_gram84_left_eq box36647_9_gram84_right_eq box36647_9_gram85_checked box36647_9_gram86_checked

private def box36647_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram83_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram87_run0 : Option (Grid 11) := box36647_9_gram87_run0Rows.map Grid.ofRows
private theorem box36647_9_gram87_run0_eq : (box36647_9_gram83_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram87_run0 := by decide +kernel

private theorem box36647_9_gram87_run : box36647_9_gram83_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram87_run0 :=
  box36647_9_gram87_run0_eq

def box36647_9_gram87 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram87_checked : box36647_9_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram83_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram87_run (by decide +kernel)

def box36647_9_gram83 : Tree 11 := .split 8 0x86a1816486a15021a265216581646152 4 5 (20662247515226) box36647_9_gram84 box36647_9_gram87
private theorem box36647_9_gram83_checked : box36647_9_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram77_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram83_run box36647_9_gram83_left_eq box36647_9_gram83_right_eq box36647_9_gram84_checked box36647_9_gram87_checked

def box36647_9_gram77 : Tree 11 := .split 7 0x8194619491649154619498649564 5 6 (72774703502950) box36647_9_gram78 box36647_9_gram83
private theorem box36647_9_gram77_checked : box36647_9_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram76_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram77_run box36647_9_gram77_left_eq box36647_9_gram77_right_eq box36647_9_gram78_checked box36647_9_gram83_checked

private def box36647_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram76_right.bind (run row36647Orientation.signs 8 0x986486a13210816486a140515021312021a686a48194619491649154a461619498649564))).map Grid.toRows)
private def box36647_9_gram88_run0 : Option (Grid 11) := box36647_9_gram88_run0Rows.map Grid.ofRows
private theorem box36647_9_gram88_run0_eq : (box36647_9_gram76_right.bind (run row36647Orientation.signs 8 0x986486a13210816486a140515021312021a686a48194619491649154a461619498649564)) = box36647_9_gram88_run0 := by decide +kernel

private def box36647_9_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram88_run0.bind (run row36647Orientation.signs 8 0x986486a13210816486a140515021312021a686a4))).map Grid.toRows)
private def box36647_9_gram88_run8 : Option (Grid 11) := box36647_9_gram88_run8Rows.map Grid.ofRows
private theorem box36647_9_gram88_run8_eq : (box36647_9_gram88_run0.bind (run row36647Orientation.signs 8 0x986486a13210816486a140515021312021a686a4)) = box36647_9_gram88_run8 := by decide +kernel

private def box36647_9_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram88_run8.bind (run row36647Orientation.signs 2 0x986486a1))).map Grid.toRows)
private def box36647_9_gram88_run16 : Option (Grid 11) := box36647_9_gram88_run16Rows.map Grid.ofRows
private theorem box36647_9_gram88_run16_eq : (box36647_9_gram88_run8.bind (run row36647Orientation.signs 2 0x986486a1)) = box36647_9_gram88_run16 := by decide +kernel

private theorem box36647_9_gram88_run : box36647_9_gram76_right.bind (run row36647Orientation.signs 18 0x986486a13210816486a140515021312021a686a48194619491649154a461619498649564) = box36647_9_gram88_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x986486a13210816486a140515021312021a686a48194619491649154a461619498649564 box36647_9_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x986486a13210816486a140515021312021a686a4 box36647_9_gram88_run8_eq (box36647_9_gram88_run16_eq))

private def box36647_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram88_run16 0 0 5 6 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram88_left : Option (Grid 11) := box36647_9_gram88_leftRows.map Grid.ofRows
private theorem box36647_9_gram88_left_eq : splitChild? row36647Orientation.signs box36647_9_gram88_run16 0 0 5 6 (72774703502950) false = box36647_9_gram88_left := by decide +kernel

private def box36647_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram88_run16 0 0 5 6 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram88_right : Option (Grid 11) := box36647_9_gram88_rightRows.map Grid.ofRows
private theorem box36647_9_gram88_right_eq : splitChild? row36647Orientation.signs box36647_9_gram88_run16 0 0 5 6 (72774703502950) true = box36647_9_gram88_right := by decide +kernel

private def box36647_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram88_left.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021928682a5a26521659164816461528561))).map Grid.toRows)
private def box36647_9_gram89_run0 : Option (Grid 11) := box36647_9_gram89_run0Rows.map Grid.ofRows
private theorem box36647_9_gram89_run0_eq : (box36647_9_gram88_left.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021928682a5a26521659164816461528561)) = box36647_9_gram89_run0 := by decide +kernel

private def box36647_9_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram89_run0.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021))).map Grid.toRows)
private def box36647_9_gram89_run8 : Option (Grid 11) := box36647_9_gram89_run8Rows.map Grid.ofRows
private theorem box36647_9_gram89_run8_eq : (box36647_9_gram89_run0.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021)) = box36647_9_gram89_run8 := by decide +kernel

private def box36647_9_gram89_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram89_run8.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a540754265986476547083827380738792))).map Grid.toRows)
private def box36647_9_gram89_run16 : Option (Grid 11) := box36647_9_gram89_run16Rows.map Grid.ofRows
private theorem box36647_9_gram89_run16_eq : (box36647_9_gram89_run8.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a540754265986476547083827380738792)) = box36647_9_gram89_run16 := by decide +kernel

private def box36647_9_gram89_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram89_run16.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a5))).map Grid.toRows)
private def box36647_9_gram89_run24 : Option (Grid 11) := box36647_9_gram89_run24Rows.map Grid.ofRows
private theorem box36647_9_gram89_run24_eq : (box36647_9_gram89_run16.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492809270929072904142707496928682a5)) = box36647_9_gram89_run24 := by decide +kernel

private def box36647_9_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram89_run24.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492))).map Grid.toRows)
private def box36647_9_gram89_run32 : Option (Grid 11) := box36647_9_gram89_run32Rows.map Grid.ofRows
private theorem box36647_9_gram89_run32_eq : (box36647_9_gram89_run24.bind (run row36647Orientation.signs 8 0x20979286725470838273807387927492)) = box36647_9_gram89_run32 := by decide +kernel

private theorem box36647_9_gram89_run : box36647_9_gram88_left.bind (run row36647Orientation.signs 40 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021928682a5a26521659164816461528561) = box36647_9_gram89_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021928682a5a26521659164816461528561 box36647_9_gram89_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021 box36647_9_gram89_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x20979286725470838273807387927492809270929072904142707496928682a540754265986476547083827380738792 box36647_9_gram89_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x20979286725470838273807387927492809270929072904142707496928682a5 box36647_9_gram89_run24_eq (box36647_9_gram89_run32_eq))))

def box36647_9_gram89 : Tree 11 := .close 40 0x20979286725470838273807387927492809270929072904142707496928682a54075426598647654708382738073879276927492809286a18561546190415021928682a5a26521659164816461528561
private theorem box36647_9_gram89_checked : box36647_9_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram89_run (by decide +kernel)

private def box36647_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram88_right.bind (run row36647Orientation.signs 8 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561546150616041a2659164816461526052))).map Grid.toRows)
private def box36647_9_gram90_run0 : Option (Grid 11) := box36647_9_gram90_run0Rows.map Grid.ofRows
private theorem box36647_9_gram90_run0_eq : (box36647_9_gram88_right.bind (run row36647Orientation.signs 8 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561546150616041a2659164816461526052)) = box36647_9_gram90_run0 := by decide +kernel

private def box36647_9_gram90_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram90_run0.bind (run row36647Orientation.signs 8 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561))).map Grid.toRows)
private def box36647_9_gram90_run8 : Option (Grid 11) := box36647_9_gram90_run8Rows.map Grid.ofRows
private theorem box36647_9_gram90_run8_eq : (box36647_9_gram90_run0.bind (run row36647Orientation.signs 8 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561)) = box36647_9_gram90_run8 := by decide +kernel

private def box36647_9_gram90_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram90_run8.bind (run row36647Orientation.signs 8 0x97509540951050979075407550747083807387927492809270925062904160414210))).map Grid.toRows)
private def box36647_9_gram90_run16 : Option (Grid 11) := box36647_9_gram90_run16Rows.map Grid.ofRows
private theorem box36647_9_gram90_run16_eq : (box36647_9_gram90_run8.bind (run row36647Orientation.signs 8 0x97509540951050979075407550747083807387927492809270925062904160414210)) = box36647_9_gram90_run16 := by decide +kernel

private def box36647_9_gram90_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram90_run16.bind (run row36647Orientation.signs 8 0x975095409510509790754075507470838073))).map Grid.toRows)
private def box36647_9_gram90_run24 : Option (Grid 11) := box36647_9_gram90_run24Rows.map Grid.ofRows
private theorem box36647_9_gram90_run24_eq : (box36647_9_gram90_run16.bind (run row36647Orientation.signs 8 0x975095409510509790754075507470838073)) = box36647_9_gram90_run24 := by decide +kernel

private def box36647_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram90_run24.bind (run row36647Orientation.signs 1 0x9750))).map Grid.toRows)
private def box36647_9_gram90_run32 : Option (Grid 11) := box36647_9_gram90_run32Rows.map Grid.ofRows
private theorem box36647_9_gram90_run32_eq : (box36647_9_gram90_run24.bind (run row36647Orientation.signs 1 0x9750)) = box36647_9_gram90_run32 := by decide +kernel

private theorem box36647_9_gram90_run : box36647_9_gram88_right.bind (run row36647Orientation.signs 33 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561546150616041a2659164816461526052) = box36647_9_gram90_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561546150616041a2659164816461526052 box36647_9_gram90_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561 box36647_9_gram90_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x97509540951050979075407550747083807387927492809270925062904160414210 box36647_9_gram90_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x975095409510509790754075507470838073 box36647_9_gram90_run24_eq (box36647_9_gram90_run32_eq))))

def box36647_9_gram90 : Tree 11 := .close 33 0x97509540951050979075407550747083807387927492809270925062904160414210928682a5406598649564605286a18561546150616041a2659164816461526052
private theorem box36647_9_gram90_checked : box36647_9_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram90_run (by decide +kernel)

def box36647_9_gram88 : Tree 11 := .split 18 0x986486a13210816486a140515021312021a686a48194619491649154a461619498649564 5 6 (72774703502950) box36647_9_gram89 box36647_9_gram90
private theorem box36647_9_gram88_checked : box36647_9_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram76_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram88_run box36647_9_gram88_left_eq box36647_9_gram88_right_eq box36647_9_gram89_checked box36647_9_gram90_checked

def box36647_9_gram76 : Tree 11 := .split 3 0xa45242656152 4 6 (-123071375937893) box36647_9_gram77 box36647_9_gram88
private theorem box36647_9_gram76_checked : box36647_9_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram76_run box36647_9_gram76_left_eq box36647_9_gram76_right_eq box36647_9_gram77_checked box36647_9_gram88_checked

def box36647_9_gram72 : Tree 11 := .split 5 0x21a66194915442a69564 5 6 (47626367285479) box36647_9_gram73 box36647_9_gram76
theorem box36647_9_gram72_checked : box36647_9_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram72_run box36647_9_gram72_left_eq box36647_9_gram72_right_eq box36647_9_gram73_checked box36647_9_gram76_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
