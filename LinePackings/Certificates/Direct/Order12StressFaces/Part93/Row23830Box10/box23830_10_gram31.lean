module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23830Box10.Bounds

/-! # Gram checks for row 23830 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23830_10_gram31_run : box23830_10_gram5_right.bind (run row23830Orientation.signs 0 0x0) = box23830_10_gram5_right :=
  run_from_zero row23830Orientation.signs 0 box23830_10_gram5_right

private def box23830_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram5_right 0 0 0 5 (186364358596802) false).map Grid.toRows)
private def box23830_10_gram31_left : Option (Grid 12) := box23830_10_gram31_leftRows.map Grid.ofRows
private theorem box23830_10_gram31_left_eq : splitChild? row23830Orientation.signs box23830_10_gram5_right 0 0 0 5 (186364358596802) false = box23830_10_gram31_left := by decide +kernel

private def box23830_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram5_right 0 0 0 5 (186364358596802) true).map Grid.toRows)
private def box23830_10_gram31_right : Option (Grid 12) := box23830_10_gram31_rightRows.map Grid.ofRows
private theorem box23830_10_gram31_right_eq : splitChild? row23830Orientation.signs box23830_10_gram5_right 0 0 0 5 (186364358596802) true = box23830_10_gram31_right := by decide +kernel

private def box23830_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram31_left.bind (run row23830Orientation.signs 9 0x213032102130321073857032325021505310))).map Grid.toRows)
private def box23830_10_gram32_run0 : Option (Grid 12) := box23830_10_gram32_run0Rows.map Grid.ofRows
private theorem box23830_10_gram32_run0_eq : (box23830_10_gram31_left.bind (run row23830Orientation.signs 9 0x213032102130321073857032325021505310)) = box23830_10_gram32_run0 := by decide +kernel

private theorem box23830_10_gram32_run : box23830_10_gram31_left.bind (run row23830Orientation.signs 9 0x213032102130321073857032325021505310) = box23830_10_gram32_run0 :=
  box23830_10_gram32_run0_eq

private def box23830_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram32_run0 0 0 1 11 (102383735640850) false).map Grid.toRows)
private def box23830_10_gram32_left : Option (Grid 12) := box23830_10_gram32_leftRows.map Grid.ofRows
private theorem box23830_10_gram32_left_eq : splitChild? row23830Orientation.signs box23830_10_gram32_run0 0 0 1 11 (102383735640850) false = box23830_10_gram32_left := by decide +kernel

private def box23830_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram32_run0 0 0 1 11 (102383735640850) true).map Grid.toRows)
private def box23830_10_gram32_right : Option (Grid 12) := box23830_10_gram32_rightRows.map Grid.ofRows
private theorem box23830_10_gram32_right_eq : splitChild? row23830Orientation.signs box23830_10_gram32_run0 0 0 1 11 (102383735640850) true = box23830_10_gram32_right := by decide +kernel

private def box23830_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram32_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051))).map Grid.toRows)
private def box23830_10_gram33_run0 : Option (Grid 12) := box23830_10_gram33_run0Rows.map Grid.ofRows
private theorem box23830_10_gram33_run0_eq : (box23830_10_gram32_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051)) = box23830_10_gram33_run0 := by decide +kernel

private theorem box23830_10_gram33_run : box23830_10_gram32_left.bind (run row23830Orientation.signs 4 0x86b9b69054b1b051) = box23830_10_gram33_run0 :=
  box23830_10_gram33_run0_eq

private def box23830_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram33_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram33_left : Option (Grid 12) := box23830_10_gram33_leftRows.map Grid.ofRows
private theorem box23830_10_gram33_left_eq : splitChild? row23830Orientation.signs box23830_10_gram33_run0 0 0 0 5 (175620698837816) false = box23830_10_gram33_left := by decide +kernel

private def box23830_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram33_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram33_right : Option (Grid 12) := box23830_10_gram33_rightRows.map Grid.ofRows
private theorem box23830_10_gram33_right_eq : splitChild? row23830Orientation.signs box23830_10_gram33_run0 0 0 0 5 (175620698837816) true = box23830_10_gram33_right := by decide +kernel

private def box23830_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram33_left.bind (run row23830Orientation.signs 32 0x7385617275327132425121307120321076a4213074203210738575328691425164b091b061b0b690213032107385a39498b3705361b2b3514351b251b051405121505310))).map Grid.toRows)
private def box23830_10_gram34_run0 : Option (Grid 12) := box23830_10_gram34_run0Rows.map Grid.ofRows
private theorem box23830_10_gram34_run0_eq : (box23830_10_gram33_left.bind (run row23830Orientation.signs 32 0x7385617275327132425121307120321076a4213074203210738575328691425164b091b061b0b690213032107385a39498b3705361b2b3514351b251b051405121505310)) = box23830_10_gram34_run0 := by decide +kernel

private def box23830_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram34_run0.bind (run row23830Orientation.signs 2 0x73856172))).map Grid.toRows)
private def box23830_10_gram34_run32 : Option (Grid 12) := box23830_10_gram34_run32Rows.map Grid.ofRows
private theorem box23830_10_gram34_run32_eq : (box23830_10_gram34_run0.bind (run row23830Orientation.signs 2 0x73856172)) = box23830_10_gram34_run32 := by decide +kernel

private theorem box23830_10_gram34_run : box23830_10_gram33_left.bind (run row23830Orientation.signs 34 0x7385617275327132425121307120321076a4213074203210738575328691425164b091b061b0b690213032107385a39498b3705361b2b3514351b251b051405121505310) = box23830_10_gram34_run32 :=
  run_from_eq row23830Orientation.signs 32 2 0x7385617275327132425121307120321076a4213074203210738575328691425164b091b061b0b690213032107385a39498b3705361b2b3514351b251b051405121505310 box23830_10_gram34_run0_eq (box23830_10_gram34_run32_eq)

private def box23830_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram34_run32 0 0 1 11 (96813877299664) false).map Grid.toRows)
private def box23830_10_gram34_left : Option (Grid 12) := box23830_10_gram34_leftRows.map Grid.ofRows
private theorem box23830_10_gram34_left_eq : splitChild? row23830Orientation.signs box23830_10_gram34_run32 0 0 1 11 (96813877299664) false = box23830_10_gram34_left := by decide +kernel

private def box23830_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram34_run32 0 0 1 11 (96813877299664) true).map Grid.toRows)
private def box23830_10_gram34_right : Option (Grid 12) := box23830_10_gram34_rightRows.map Grid.ofRows
private theorem box23830_10_gram34_right_eq : splitChild? row23830Orientation.signs box23830_10_gram34_run32 0 0 1 11 (96813877299664) true = box23830_10_gram34_right := by decide +kernel

private def box23830_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram34_left.bind (run row23830Orientation.signs 32 0x65878576867576a465727652753286b185b164b0b6408130742064a774a6738580b476a442537652753285b184b143514251405164b0b69084307420738542538153805365b2753285b154b1b251b051))).map Grid.toRows)
private def box23830_10_gram35_run0 : Option (Grid 12) := box23830_10_gram35_run0Rows.map Grid.ofRows
private theorem box23830_10_gram35_run0_eq : (box23830_10_gram34_left.bind (run row23830Orientation.signs 32 0x65878576867576a465727652753286b185b164b0b6408130742064a774a6738580b476a442537652753285b184b143514251405164b0b69084307420738542538153805365b2753285b154b1b251b051)) = box23830_10_gram35_run0 := by decide +kernel

private def box23830_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram35_run0.bind (run row23830Orientation.signs 8 0x65878576867576a465727652753286b1))).map Grid.toRows)
private def box23830_10_gram35_run32 : Option (Grid 12) := box23830_10_gram35_run32Rows.map Grid.ofRows
private theorem box23830_10_gram35_run32_eq : (box23830_10_gram35_run0.bind (run row23830Orientation.signs 8 0x65878576867576a465727652753286b1)) = box23830_10_gram35_run32 := by decide +kernel

private theorem box23830_10_gram35_run : box23830_10_gram34_left.bind (run row23830Orientation.signs 40 0x65878576867576a465727652753286b185b164b0b6408130742064a774a6738580b476a442537652753285b184b143514251405164b0b69084307420738542538153805365b2753285b154b1b251b051) = box23830_10_gram35_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x65878576867576a465727652753286b185b164b0b6408130742064a774a6738580b476a442537652753285b184b143514251405164b0b69084307420738542538153805365b2753285b154b1b251b051 box23830_10_gram35_run0_eq (box23830_10_gram35_run32_eq)

def box23830_10_gram35 : Tree 12 := .close 40 0x65878576867576a465727652753286b185b164b0b6408130742064a774a6738580b476a442537652753285b184b143514251405164b0b69084307420738542538153805365b2753285b154b1b251b051
private theorem box23830_10_gram35_checked : box23830_10_gram35.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram35_run (by decide +kernel)

private def box23830_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram34_right.bind (run row23830Orientation.signs 32 0x964064a774a676a460a4a094a964a0727652753294b064b0742064a774a6738576a44253a24365b2a3727652753285b143514251405164b0b6907420738542538153a24365b2a37285b154b1b251b051))).map Grid.toRows)
private def box23830_10_gram36_run0 : Option (Grid 12) := box23830_10_gram36_run0Rows.map Grid.ofRows
private theorem box23830_10_gram36_run0_eq : (box23830_10_gram34_right.bind (run row23830Orientation.signs 32 0x964064a774a676a460a4a094a964a0727652753294b064b0742064a774a6738576a44253a24365b2a3727652753285b143514251405164b0b6907420738542538153a24365b2a37285b154b1b251b051)) = box23830_10_gram36_run0 := by decide +kernel

private def box23830_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram36_run0.bind (run row23830Orientation.signs 8 0x964064a774a676a460a4a094a964a072))).map Grid.toRows)
private def box23830_10_gram36_run32 : Option (Grid 12) := box23830_10_gram36_run32Rows.map Grid.ofRows
private theorem box23830_10_gram36_run32_eq : (box23830_10_gram36_run0.bind (run row23830Orientation.signs 8 0x964064a774a676a460a4a094a964a072)) = box23830_10_gram36_run32 := by decide +kernel

private theorem box23830_10_gram36_run : box23830_10_gram34_right.bind (run row23830Orientation.signs 40 0x964064a774a676a460a4a094a964a0727652753294b064b0742064a774a6738576a44253a24365b2a3727652753285b143514251405164b0b6907420738542538153a24365b2a37285b154b1b251b051) = box23830_10_gram36_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x964064a774a676a460a4a094a964a0727652753294b064b0742064a774a6738576a44253a24365b2a3727652753285b143514251405164b0b6907420738542538153a24365b2a37285b154b1b251b051 box23830_10_gram36_run0_eq (box23830_10_gram36_run32_eq)

def box23830_10_gram36 : Tree 12 := .close 40 0x964064a774a676a460a4a094a964a0727652753294b064b0742064a774a6738576a44253a24365b2a3727652753285b143514251405164b0b6907420738542538153a24365b2a37285b154b1b251b051
private theorem box23830_10_gram36_checked : box23830_10_gram36.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram36_run (by decide +kernel)

def box23830_10_gram34 : Tree 12 := .split 34 0x7385617275327132425121307120321076a4213074203210738575328691425164b091b061b0b690213032107385a39498b3705361b2b3514351b251b051405121505310 1 11 (96813877299664) box23830_10_gram35 box23830_10_gram36
private theorem box23830_10_gram34_checked : box23830_10_gram34.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram34_run box23830_10_gram34_left_eq box23830_10_gram34_right_eq box23830_10_gram35_checked box23830_10_gram36_checked

private def box23830_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram33_right.bind (run row23830Orientation.signs 10 0xb7207120321070534351b251b051405121505310))).map Grid.toRows)
private def box23830_10_gram37_run0 : Option (Grid 12) := box23830_10_gram37_run0Rows.map Grid.ofRows
private theorem box23830_10_gram37_run0_eq : (box23830_10_gram33_right.bind (run row23830Orientation.signs 10 0xb7207120321070534351b251b051405121505310)) = box23830_10_gram37_run0 := by decide +kernel

private theorem box23830_10_gram37_run : box23830_10_gram33_right.bind (run row23830Orientation.signs 10 0xb7207120321070534351b251b051405121505310) = box23830_10_gram37_run0 :=
  box23830_10_gram37_run0_eq

private def box23830_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram37_run0 0 0 1 11 (96813877299664) false).map Grid.toRows)
private def box23830_10_gram37_left : Option (Grid 12) := box23830_10_gram37_leftRows.map Grid.ofRows
private theorem box23830_10_gram37_left_eq : splitChild? row23830Orientation.signs box23830_10_gram37_run0 0 0 1 11 (96813877299664) false = box23830_10_gram37_left := by decide +kernel

private def box23830_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram37_run0 0 0 1 11 (96813877299664) true).map Grid.toRows)
private def box23830_10_gram37_right : Option (Grid 12) := box23830_10_gram37_rightRows.map Grid.ofRows
private theorem box23830_10_gram37_right_eq : splitChild? row23830Orientation.signs box23830_10_gram37_run0 0 0 1 11 (96813877299664) true = box23830_10_gram37_right := by decide +kernel

private def box23830_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram37_left.bind (run row23830Orientation.signs 32 0x8176867571b476a4617286b1b781654164b061b0b690b760b64064a774a676a470539043867276427532713294b064b0b6907420738576a4425390434351405194b064b074208253425385b154b1b051))).map Grid.toRows)
private def box23830_10_gram38_run0 : Option (Grid 12) := box23830_10_gram38_run0Rows.map Grid.ofRows
private theorem box23830_10_gram38_run0_eq : (box23830_10_gram37_left.bind (run row23830Orientation.signs 32 0x8176867571b476a4617286b1b781654164b061b0b690b760b64064a774a676a470539043867276427532713294b064b0b6907420738576a4425390434351405194b064b074208253425385b154b1b051)) = box23830_10_gram38_run0 := by decide +kernel

private def box23830_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram38_run0.bind (run row23830Orientation.signs 8 0x8176867571b476a4617286b1b7816541))).map Grid.toRows)
private def box23830_10_gram38_run32 : Option (Grid 12) := box23830_10_gram38_run32Rows.map Grid.ofRows
private theorem box23830_10_gram38_run32_eq : (box23830_10_gram38_run0.bind (run row23830Orientation.signs 8 0x8176867571b476a4617286b1b7816541)) = box23830_10_gram38_run32 := by decide +kernel

private theorem box23830_10_gram38_run : box23830_10_gram37_left.bind (run row23830Orientation.signs 40 0x8176867571b476a4617286b1b781654164b061b0b690b760b64064a774a676a470539043867276427532713294b064b0b6907420738576a4425390434351405194b064b074208253425385b154b1b051) = box23830_10_gram38_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x8176867571b476a4617286b1b781654164b061b0b690b760b64064a774a676a470539043867276427532713294b064b0b6907420738576a4425390434351405194b064b074208253425385b154b1b051 box23830_10_gram38_run0_eq (box23830_10_gram38_run32_eq)

def box23830_10_gram38 : Tree 12 := .close 40 0x8176867571b476a4617286b1b781654164b061b0b690b760b64064a774a676a470539043867276427532713294b064b0b6907420738576a4425390434351405194b064b074208253425385b154b1b051
private theorem box23830_10_gram38_checked : box23830_10_gram38.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram38_run (by decide +kernel)

private def box23830_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram37_right.bind (run row23830Orientation.signs 31 0xa094a9649043a07294b064a774a6a296a27676a464b0b690924064a774a676a442539043764294b064b0b69032407420425390434351405194b054b1b051))).map Grid.toRows)
private def box23830_10_gram39_run0 : Option (Grid 12) := box23830_10_gram39_run0Rows.map Grid.ofRows
private theorem box23830_10_gram39_run0_eq : (box23830_10_gram37_right.bind (run row23830Orientation.signs 31 0xa094a9649043a07294b064a774a6a296a27676a464b0b690924064a774a676a442539043764294b064b0b69032407420425390434351405194b054b1b051)) = box23830_10_gram39_run0 := by decide +kernel

private theorem box23830_10_gram39_run : box23830_10_gram37_right.bind (run row23830Orientation.signs 31 0xa094a9649043a07294b064a774a6a296a27676a464b0b690924064a774a676a442539043764294b064b0b69032407420425390434351405194b054b1b051) = box23830_10_gram39_run0 :=
  box23830_10_gram39_run0_eq

def box23830_10_gram39 : Tree 12 := .close 31 0xa094a9649043a07294b064a774a6a296a27676a464b0b690924064a774a676a442539043764294b064b0b69032407420425390434351405194b054b1b051
private theorem box23830_10_gram39_checked : box23830_10_gram39.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram39_run (by decide +kernel)

def box23830_10_gram37 : Tree 12 := .split 10 0xb7207120321070534351b251b051405121505310 1 11 (96813877299664) box23830_10_gram38 box23830_10_gram39
private theorem box23830_10_gram37_checked : box23830_10_gram37.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram37_run box23830_10_gram37_left_eq box23830_10_gram37_right_eq box23830_10_gram38_checked box23830_10_gram39_checked

def box23830_10_gram33 : Tree 12 := .split 4 0x86b9b69054b1b051 0 5 (175620698837816) box23830_10_gram34 box23830_10_gram37
private theorem box23830_10_gram33_checked : box23830_10_gram33.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram33_run box23830_10_gram33_left_eq box23830_10_gram33_right_eq box23830_10_gram34_checked box23830_10_gram37_checked

private def box23830_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram32_right.bind (run row23830Orientation.signs 3 0xa394435154b1))).map Grid.toRows)
private def box23830_10_gram40_run0 : Option (Grid 12) := box23830_10_gram40_run0Rows.map Grid.ofRows
private theorem box23830_10_gram40_run0_eq : (box23830_10_gram32_right.bind (run row23830Orientation.signs 3 0xa394435154b1)) = box23830_10_gram40_run0 := by decide +kernel

private theorem box23830_10_gram40_run : box23830_10_gram32_right.bind (run row23830Orientation.signs 3 0xa394435154b1) = box23830_10_gram40_run0 :=
  box23830_10_gram40_run0_eq

private def box23830_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram40_run0 0 0 0 5 (175620698837816) false).map Grid.toRows)
private def box23830_10_gram40_left : Option (Grid 12) := box23830_10_gram40_leftRows.map Grid.ofRows
private theorem box23830_10_gram40_left_eq : splitChild? row23830Orientation.signs box23830_10_gram40_run0 0 0 0 5 (175620698837816) false = box23830_10_gram40_left := by decide +kernel

private def box23830_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram40_run0 0 0 0 5 (175620698837816) true).map Grid.toRows)
private def box23830_10_gram40_right : Option (Grid 12) := box23830_10_gram40_rightRows.map Grid.ofRows
private theorem box23830_10_gram40_right_eq : splitChild? row23830Orientation.signs box23830_10_gram40_run0 0 0 0 5 (175620698837816) true = box23830_10_gram40_right := by decide +kernel

private def box23830_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram40_left.bind (run row23830Orientation.signs 32 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940924032107385a372a07275324251a541213032107385a194a243a3727532425194b064b0b6902130321073857053a243a37243514251b0514051325021505310))).map Grid.toRows)
private def box23830_10_gram41_run0 : Option (Grid 12) := box23830_10_gram41_run0Rows.map Grid.ofRows
private theorem box23830_10_gram41_run0_eq : (box23830_10_gram40_left.bind (run row23830Orientation.signs 32 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940924032107385a372a07275324251a541213032107385a194a243a3727532425194b064b0b6902130321073857053a243a37243514251b0514051325021505310)) = box23830_10_gram41_run0 := by decide +kernel

private def box23830_10_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram41_run0.bind (run row23830Orientation.signs 17 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940))).map Grid.toRows)
private def box23830_10_gram41_run32 : Option (Grid 12) := box23830_10_gram41_run32Rows.map Grid.ofRows
private theorem box23830_10_gram41_run32_eq : (box23830_10_gram41_run0.bind (run row23830Orientation.signs 17 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940)) = box23830_10_gram41_run32 := by decide +kernel

private theorem box23830_10_gram41_run : box23830_10_gram40_left.bind (run row23830Orientation.signs 49 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940924032107385a372a07275324251a541213032107385a194a243a3727532425194b064b0b6902130321073857053a243a37243514251b0514051325021505310) = box23830_10_gram41_run32 :=
  run_from_eq row23830Orientation.signs 32 17 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940924032107385a372a07275324251a541213032107385a194a243a3727532425194b064b0b6902130321073857053a243a37243514251b0514051325021505310 box23830_10_gram41_run0_eq (box23830_10_gram41_run32_eq)

def box23830_10_gram41 : Tree 12 := .close 49 0x60a4a094a043a372a072a962a3426490a940924094a642a6a296a375a543a243a940924032107385a372a07275324251a541213032107385a194a243a3727532425194b064b0b6902130321073857053a243a37243514251b0514051325021505310
private theorem box23830_10_gram41_checked : box23830_10_gram41.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram41_run (by decide +kernel)

private def box23830_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram40_right.bind (run row23830Orientation.signs 13 0xa372a243a37242537053a24332107385a3724351425121505310))).map Grid.toRows)
private def box23830_10_gram42_run0 : Option (Grid 12) := box23830_10_gram42_run0Rows.map Grid.ofRows
private theorem box23830_10_gram42_run0_eq : (box23830_10_gram40_right.bind (run row23830Orientation.signs 13 0xa372a243a37242537053a24332107385a3724351425121505310)) = box23830_10_gram42_run0 := by decide +kernel

private theorem box23830_10_gram42_run : box23830_10_gram40_right.bind (run row23830Orientation.signs 13 0xa372a243a37242537053a24332107385a3724351425121505310) = box23830_10_gram42_run0 :=
  box23830_10_gram42_run0_eq

private def box23830_10_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram42_run0 0 0 1 11 (107953593982036) false).map Grid.toRows)
private def box23830_10_gram42_left : Option (Grid 12) := box23830_10_gram42_leftRows.map Grid.ofRows
private theorem box23830_10_gram42_left_eq : splitChild? row23830Orientation.signs box23830_10_gram42_run0 0 0 1 11 (107953593982036) false = box23830_10_gram42_left := by decide +kernel

private def box23830_10_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram42_run0 0 0 1 11 (107953593982036) true).map Grid.toRows)
private def box23830_10_gram42_right : Option (Grid 12) := box23830_10_gram42_rightRows.map Grid.ofRows
private theorem box23830_10_gram42_right_eq : splitChild? row23830Orientation.signs box23830_10_gram42_run0 0 0 1 11 (107953593982036) true = box23830_10_gram42_right := by decide +kernel

private def box23830_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram42_left.bind (run row23830Orientation.signs 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051))).map Grid.toRows)
private def box23830_10_gram43_run0 : Option (Grid 12) := box23830_10_gram43_run0Rows.map Grid.ofRows
private theorem box23830_10_gram43_run0_eq : (box23830_10_gram42_left.bind (run row23830Orientation.signs 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051)) = box23830_10_gram43_run0 := by decide +kernel

private theorem box23830_10_gram43_run : box23830_10_gram42_left.bind (run row23830Orientation.signs 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051) = box23830_10_gram43_run0 :=
  box23830_10_gram43_run0_eq

def box23830_10_gram43 : Tree 12 := .close 12 0x94a664b0b690a940a07294b0a24343514051425354b1b051
private theorem box23830_10_gram43_checked : box23830_10_gram43.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram42_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram43_run (by decide +kernel)

private def box23830_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram42_right.bind (run row23830Orientation.signs 11 0x94a6a940a07294b064b0a24343514051b69054b1b051))).map Grid.toRows)
private def box23830_10_gram44_run0 : Option (Grid 12) := box23830_10_gram44_run0Rows.map Grid.ofRows
private theorem box23830_10_gram44_run0_eq : (box23830_10_gram42_right.bind (run row23830Orientation.signs 11 0x94a6a940a07294b064b0a24343514051b69054b1b051)) = box23830_10_gram44_run0 := by decide +kernel

private theorem box23830_10_gram44_run : box23830_10_gram42_right.bind (run row23830Orientation.signs 11 0x94a6a940a07294b064b0a24343514051b69054b1b051) = box23830_10_gram44_run0 :=
  box23830_10_gram44_run0_eq

def box23830_10_gram44 : Tree 12 := .close 11 0x94a6a940a07294b064b0a24343514051b69054b1b051
private theorem box23830_10_gram44_checked : box23830_10_gram44.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram42_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram44_run (by decide +kernel)

def box23830_10_gram42 : Tree 12 := .split 13 0xa372a243a37242537053a24332107385a3724351425121505310 1 11 (107953593982036) box23830_10_gram43 box23830_10_gram44
private theorem box23830_10_gram42_checked : box23830_10_gram42.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram42_run box23830_10_gram42_left_eq box23830_10_gram42_right_eq box23830_10_gram43_checked box23830_10_gram44_checked

def box23830_10_gram40 : Tree 12 := .split 3 0xa394435154b1 0 5 (175620698837816) box23830_10_gram41 box23830_10_gram42
private theorem box23830_10_gram40_checked : box23830_10_gram40.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram40_run box23830_10_gram40_left_eq box23830_10_gram40_right_eq box23830_10_gram41_checked box23830_10_gram42_checked

def box23830_10_gram32 : Tree 12 := .split 9 0x213032102130321073857032325021505310 1 11 (102383735640850) box23830_10_gram33 box23830_10_gram40
private theorem box23830_10_gram32_checked : box23830_10_gram32.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram32_run box23830_10_gram32_left_eq box23830_10_gram32_right_eq box23830_10_gram33_checked box23830_10_gram40_checked

private theorem box23830_10_gram45_run : box23830_10_gram31_right.bind (run row23830Orientation.signs 0 0x0) = box23830_10_gram31_right :=
  run_from_zero row23830Orientation.signs 0 box23830_10_gram31_right

private def box23830_10_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram31_right 0 0 1 11 (102383735640850) false).map Grid.toRows)
private def box23830_10_gram45_left : Option (Grid 12) := box23830_10_gram45_leftRows.map Grid.ofRows
private theorem box23830_10_gram45_left_eq : splitChild? row23830Orientation.signs box23830_10_gram31_right 0 0 1 11 (102383735640850) false = box23830_10_gram45_left := by decide +kernel

private def box23830_10_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram31_right 0 0 1 11 (102383735640850) true).map Grid.toRows)
private def box23830_10_gram45_right : Option (Grid 12) := box23830_10_gram45_rightRows.map Grid.ofRows
private theorem box23830_10_gram45_right_eq : splitChild? row23830Orientation.signs box23830_10_gram31_right 0 0 1 11 (102383735640850) true = box23830_10_gram45_right := by decide +kernel

private def box23830_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram45_left.bind (run row23830Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23830_10_gram46_run0 : Option (Grid 12) := box23830_10_gram46_run0Rows.map Grid.ofRows
private theorem box23830_10_gram46_run0_eq : (box23830_10_gram45_left.bind (run row23830Orientation.signs 1 0x54b1)) = box23830_10_gram46_run0 := by decide +kernel

private theorem box23830_10_gram46_run : box23830_10_gram45_left.bind (run row23830Orientation.signs 1 0x54b1) = box23830_10_gram46_run0 :=
  box23830_10_gram46_run0_eq

private def box23830_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram46_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram46_left : Option (Grid 12) := box23830_10_gram46_leftRows.map Grid.ofRows
private theorem box23830_10_gram46_left_eq : splitChild? row23830Orientation.signs box23830_10_gram46_run0 0 0 0 5 (197108018355788) false = box23830_10_gram46_left := by decide +kernel

private def box23830_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram46_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram46_right : Option (Grid 12) := box23830_10_gram46_rightRows.map Grid.ofRows
private theorem box23830_10_gram46_right_eq : splitChild? row23830Orientation.signs box23830_10_gram46_run0 0 0 0 5 (197108018355788) true = box23830_10_gram46_right := by decide +kernel

private def box23830_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram46_left.bind (run row23830Orientation.signs 12 0x904394b0904394b0321070324351b0514051325021505310))).map Grid.toRows)
private def box23830_10_gram47_run0 : Option (Grid 12) := box23830_10_gram47_run0Rows.map Grid.ofRows
private theorem box23830_10_gram47_run0_eq : (box23830_10_gram46_left.bind (run row23830Orientation.signs 12 0x904394b0904394b0321070324351b0514051325021505310)) = box23830_10_gram47_run0 := by decide +kernel

private theorem box23830_10_gram47_run : box23830_10_gram46_left.bind (run row23830Orientation.signs 12 0x904394b0904394b0321070324351b0514051325021505310) = box23830_10_gram47_run0 :=
  box23830_10_gram47_run0_eq

private def box23830_10_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram47_run0 0 0 1 11 (96813877299664) false).map Grid.toRows)
private def box23830_10_gram47_left : Option (Grid 12) := box23830_10_gram47_leftRows.map Grid.ofRows
private theorem box23830_10_gram47_left_eq : splitChild? row23830Orientation.signs box23830_10_gram47_run0 0 0 1 11 (96813877299664) false = box23830_10_gram47_left := by decide +kernel

private def box23830_10_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram47_run0 0 0 1 11 (96813877299664) true).map Grid.toRows)
private def box23830_10_gram47_right : Option (Grid 12) := box23830_10_gram47_rightRows.map Grid.ofRows
private theorem box23830_10_gram47_right_eq : splitChild? row23830Orientation.signs box23830_10_gram47_run0 0 0 1 11 (96813877299664) true = box23830_10_gram47_right := by decide +kernel

private def box23830_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram47_left.bind (run row23830Orientation.signs 32 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430742064a774a6a296a27680b476a442539043764294b064b0b6906490924032408430742086b94253904370324351405194b0b69032407385425385b154b1b051))).map Grid.toRows)
private def box23830_10_gram48_run0 : Option (Grid 12) := box23830_10_gram48_run0Rows.map Grid.ofRows
private theorem box23830_10_gram48_run0_eq : (box23830_10_gram47_left.bind (run row23830Orientation.signs 32 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430742064a774a6a296a27680b476a442539043764294b064b0b6906490924032408430742086b94253904370324351405194b0b69032407385425385b154b1b051)) = box23830_10_gram48_run0 := by decide +kernel

private def box23830_10_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram48_run0.bind (run row23830Orientation.signs 21 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430))).map Grid.toRows)
private def box23830_10_gram48_run32 : Option (Grid 12) := box23830_10_gram48_run32Rows.map Grid.ofRows
private theorem box23830_10_gram48_run32_eq : (box23830_10_gram48_run0.bind (run row23830Orientation.signs 21 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430)) = box23830_10_gram48_run32 := by decide +kernel

private theorem box23830_10_gram48_run : box23830_10_gram47_left.bind (run row23830Orientation.signs 53 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430742064a774a6a296a27680b476a442539043764294b064b0b6906490924032408430742086b94253904370324351405194b0b69032407385425385b154b1b051) = box23830_10_gram48_run32 :=
  run_from_eq row23830Orientation.signs 32 21 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430742064a774a6a296a27680b476a442539043764294b064b0b6906490924032408430742086b94253904370324351405194b0b69032407385425385b154b1b051 box23830_10_gram48_run0_eq (box23830_10_gram48_run32_eq)

def box23830_10_gram48 : Tree 12 := .close 53 0x70868076867580b476a460a4a0947094a96497436572a0729762764286b1654164b061b0b690b6408430742064a774a6a296a27680b476a442539043764294b064b0b6906490924032408430742086b94253904370324351405194b0b69032407385425385b154b1b051
private theorem box23830_10_gram48_checked : box23830_10_gram48.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram47_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram48_run (by decide +kernel)

private def box23830_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram47_right.bind (run row23830Orientation.signs 32 0x7640742064a742a774a670a6a27676a460a4a094a964a072764264b0b690742064a774a6a296a27676a442539043764294b064b0b69064909240324074204253705390434351405194b0738554b1b051))).map Grid.toRows)
private def box23830_10_gram49_run0 : Option (Grid 12) := box23830_10_gram49_run0Rows.map Grid.ofRows
private theorem box23830_10_gram49_run0_eq : (box23830_10_gram47_right.bind (run row23830Orientation.signs 32 0x7640742064a742a774a670a6a27676a460a4a094a964a072764264b0b690742064a774a6a296a27676a442539043764294b064b0b69064909240324074204253705390434351405194b0738554b1b051)) = box23830_10_gram49_run0 := by decide +kernel

private def box23830_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram49_run0.bind (run row23830Orientation.signs 8 0x7640742064a742a774a670a6a27676a4))).map Grid.toRows)
private def box23830_10_gram49_run32 : Option (Grid 12) := box23830_10_gram49_run32Rows.map Grid.ofRows
private theorem box23830_10_gram49_run32_eq : (box23830_10_gram49_run0.bind (run row23830Orientation.signs 8 0x7640742064a742a774a670a6a27676a4)) = box23830_10_gram49_run32 := by decide +kernel

private theorem box23830_10_gram49_run : box23830_10_gram47_right.bind (run row23830Orientation.signs 40 0x7640742064a742a774a670a6a27676a460a4a094a964a072764264b0b690742064a774a6a296a27676a442539043764294b064b0b69064909240324074204253705390434351405194b0738554b1b051) = box23830_10_gram49_run32 :=
  run_from_eq row23830Orientation.signs 32 8 0x7640742064a742a774a670a6a27676a460a4a094a964a072764264b0b690742064a774a6a296a27676a442539043764294b064b0b69064909240324074204253705390434351405194b0738554b1b051 box23830_10_gram49_run0_eq (box23830_10_gram49_run32_eq)

def box23830_10_gram49 : Tree 12 := .close 40 0x7640742064a742a774a670a6a27676a460a4a094a964a072764264b0b690742064a774a6a296a27676a442539043764294b064b0b69064909240324074204253705390434351405194b0738554b1b051
private theorem box23830_10_gram49_checked : box23830_10_gram49.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram47_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram49_run (by decide +kernel)

def box23830_10_gram47 : Tree 12 := .split 12 0x904394b0904394b0321070324351b0514051325021505310 1 11 (96813877299664) box23830_10_gram48 box23830_10_gram49
private theorem box23830_10_gram47_checked : box23830_10_gram47.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram46_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram47_run box23830_10_gram47_left_eq box23830_10_gram47_right_eq box23830_10_gram48_checked box23830_10_gram49_checked

private def box23830_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram46_right.bind (run row23830Orientation.signs 17 0x904394b032404253904394b032404253904394b0904394b090434351b05140515310))).map Grid.toRows)
private def box23830_10_gram50_run0 : Option (Grid 12) := box23830_10_gram50_run0Rows.map Grid.ofRows
private theorem box23830_10_gram50_run0_eq : (box23830_10_gram46_right.bind (run row23830Orientation.signs 17 0x904394b032404253904394b032404253904394b0904394b090434351b05140515310)) = box23830_10_gram50_run0 := by decide +kernel

private theorem box23830_10_gram50_run : box23830_10_gram46_right.bind (run row23830Orientation.signs 17 0x904394b032404253904394b032404253904394b0904394b090434351b05140515310) = box23830_10_gram50_run0 :=
  box23830_10_gram50_run0_eq

private def box23830_10_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram50_run0 0 0 1 11 (96813877299664) false).map Grid.toRows)
private def box23830_10_gram50_left : Option (Grid 12) := box23830_10_gram50_leftRows.map Grid.ofRows
private theorem box23830_10_gram50_left_eq : splitChild? row23830Orientation.signs box23830_10_gram50_run0 0 0 1 11 (96813877299664) false = box23830_10_gram50_left := by decide +kernel

private def box23830_10_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram50_run0 0 0 1 11 (96813877299664) true).map Grid.toRows)
private def box23830_10_gram50_right : Option (Grid 12) := box23830_10_gram50_rightRows.map Grid.ofRows
private theorem box23830_10_gram50_right_eq : splitChild? row23830Orientation.signs box23830_10_gram50_run0 0 0 1 11 (96813877299664) true = box23830_10_gram50_right := by decide +kernel

private def box23830_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram50_left.bind (run row23830Orientation.signs 32 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642649063409240742086b964a774a676a4425390437642654194b064b061b0b69064903240742082534253904370324351405194b03240738598b3425385b154b1b351b051))).map Grid.toRows)
private def box23830_10_gram51_run0 : Option (Grid 12) := box23830_10_gram51_run0Rows.map Grid.ofRows
private theorem box23830_10_gram51_run0_eq : (box23830_10_gram50_left.bind (run row23830Orientation.signs 32 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642649063409240742086b964a774a676a4425390437642654194b064b061b0b69064903240742082534253904370324351405194b03240738598b3425385b154b1b351b051)) = box23830_10_gram51_run0 := by decide +kernel

private def box23830_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram51_run0.bind (run row23830Orientation.signs 20 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a486726572764264906340))).map Grid.toRows)
private def box23830_10_gram51_run32 : Option (Grid 12) := box23830_10_gram51_run32Rows.map Grid.ofRows
private theorem box23830_10_gram51_run32_eq : (box23830_10_gram51_run0.bind (run row23830Orientation.signs 20 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a486726572764264906340)) = box23830_10_gram51_run32 := by decide +kernel

private theorem box23830_10_gram51_run : box23830_10_gram50_left.bind (run row23830Orientation.signs 52 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642649063409240742086b964a774a676a4425390437642654194b064b061b0b69064903240742082534253904370324351405194b03240738598b3425385b154b1b351b051) = box23830_10_gram51_run32 :=
  run_from_eq row23830Orientation.signs 32 20 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642649063409240742086b964a774a676a4425390437642654194b064b061b0b69064903240742082534253904370324351405194b03240738598b3425385b154b1b351b051 box23830_10_gram51_run0_eq (box23830_10_gram51_run32_eq)

def box23830_10_gram51 : Tree 12 := .close 52 0xa0646493a072607276427042742063b864a742a774a6a296a276867576a4867265727642649063409240742086b964a774a676a4425390437642654194b064b061b0b69064903240742082534253904370324351405194b03240738598b3425385b154b1b351b051
private theorem box23830_10_gram51_checked : box23830_10_gram51.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram50_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram51_run (by decide +kernel)

private def box23830_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram50_right.bind (run row23830Orientation.signs 32 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b061b0b6909240742064a774a6a296a27676a4425390437652654194b064b061b0b69064909240324074204253904370324351405194b032407385425354b1b051))).map Grid.toRows)
private def box23830_10_gram52_run0 : Option (Grid 12) := box23830_10_gram52_run0Rows.map Grid.ofRows
private theorem box23830_10_gram52_run0_eq : (box23830_10_gram50_right.bind (run row23830Orientation.signs 32 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b061b0b6909240742064a774a6a296a27676a4425390437652654194b064b061b0b69064909240324074204253904370324351405194b032407385425354b1b051)) = box23830_10_gram52_run0 := by decide +kernel

private def box23830_10_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram52_run0.bind (run row23830Orientation.signs 22 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b0))).map Grid.toRows)
private def box23830_10_gram52_run32 : Option (Grid 12) := box23830_10_gram52_run32Rows.map Grid.ofRows
private theorem box23830_10_gram52_run32_eq : (box23830_10_gram52_run0.bind (run row23830Orientation.signs 22 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b0)) = box23830_10_gram52_run32 := by decide +kernel

private theorem box23830_10_gram52_run : box23830_10_gram50_right.bind (run row23830Orientation.signs 54 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b061b0b6909240742064a774a6a296a27676a4425390437652654194b064b061b0b69064909240324074204253904370324351405194b032407385425354b1b051) = box23830_10_gram52_run32 :=
  run_from_eq row23830Orientation.signs 32 22 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b061b0b6909240742064a774a6a296a27676a4425390437652654194b064b061b0b69064909240324074204253904370324351405194b032407385425354b1b051 box23830_10_gram52_run0_eq (box23830_10_gram52_run32_eq)

def box23830_10_gram52 : Tree 12 := .close 54 0xa064a072604264b0b690b64064a742a774a6a296a27676a460a4a094a9649043a07276527032654194b064b061b0b6909240742064a774a6a296a27676a4425390437652654194b064b061b0b69064909240324074204253904370324351405194b032407385425354b1b051
private theorem box23830_10_gram52_checked : box23830_10_gram52.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram50_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram52_run (by decide +kernel)

def box23830_10_gram50 : Tree 12 := .split 17 0x904394b032404253904394b032404253904394b0904394b090434351b05140515310 1 11 (96813877299664) box23830_10_gram51 box23830_10_gram52
private theorem box23830_10_gram50_checked : box23830_10_gram50.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram50_run box23830_10_gram50_left_eq box23830_10_gram50_right_eq box23830_10_gram51_checked box23830_10_gram52_checked

def box23830_10_gram46 : Tree 12 := .split 1 0x54b1 0 5 (197108018355788) box23830_10_gram47 box23830_10_gram50
private theorem box23830_10_gram46_checked : box23830_10_gram46.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram45_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram46_run box23830_10_gram46_left_eq box23830_10_gram46_right_eq box23830_10_gram47_checked box23830_10_gram50_checked

private def box23830_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram45_right.bind (run row23830Orientation.signs 2 0x98b154b1))).map Grid.toRows)
private def box23830_10_gram53_run0 : Option (Grid 12) := box23830_10_gram53_run0Rows.map Grid.ofRows
private theorem box23830_10_gram53_run0_eq : (box23830_10_gram45_right.bind (run row23830Orientation.signs 2 0x98b154b1)) = box23830_10_gram53_run0 := by decide +kernel

private theorem box23830_10_gram53_run : box23830_10_gram45_right.bind (run row23830Orientation.signs 2 0x98b154b1) = box23830_10_gram53_run0 :=
  box23830_10_gram53_run0_eq

private def box23830_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram53_run0 0 0 0 5 (197108018355788) false).map Grid.toRows)
private def box23830_10_gram53_left : Option (Grid 12) := box23830_10_gram53_leftRows.map Grid.ofRows
private theorem box23830_10_gram53_left_eq : splitChild? row23830Orientation.signs box23830_10_gram53_run0 0 0 0 5 (197108018355788) false = box23830_10_gram53_left := by decide +kernel

private def box23830_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram53_run0 0 0 0 5 (197108018355788) true).map Grid.toRows)
private def box23830_10_gram53_right : Option (Grid 12) := box23830_10_gram53_rightRows.map Grid.ofRows
private theorem box23830_10_gram53_right_eq : splitChild? row23830Orientation.signs box23830_10_gram53_run0 0 0 0 5 (197108018355788) true = box23830_10_gram53_right := by decide +kernel

private def box23830_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram53_left.bind (run row23830Orientation.signs 14 0xa372a243a372ba94a394425394b0321073854351b051405121505310))).map Grid.toRows)
private def box23830_10_gram54_run0 : Option (Grid 12) := box23830_10_gram54_run0Rows.map Grid.ofRows
private theorem box23830_10_gram54_run0_eq : (box23830_10_gram53_left.bind (run row23830Orientation.signs 14 0xa372a243a372ba94a394425394b0321073854351b051405121505310)) = box23830_10_gram54_run0 := by decide +kernel

private theorem box23830_10_gram54_run : box23830_10_gram53_left.bind (run row23830Orientation.signs 14 0xa372a243a372ba94a394425394b0321073854351b051405121505310) = box23830_10_gram54_run0 :=
  box23830_10_gram54_run0_eq

private def box23830_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram54_run0 0 0 1 11 (107953593982036) false).map Grid.toRows)
private def box23830_10_gram54_left : Option (Grid 12) := box23830_10_gram54_leftRows.map Grid.ofRows
private theorem box23830_10_gram54_left_eq : splitChild? row23830Orientation.signs box23830_10_gram54_run0 0 0 1 11 (107953593982036) false = box23830_10_gram54_left := by decide +kernel

private def box23830_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram54_run0 0 0 1 11 (107953593982036) true).map Grid.toRows)
private def box23830_10_gram54_right : Option (Grid 12) := box23830_10_gram54_rightRows.map Grid.ofRows
private theorem box23830_10_gram54_right_eq : splitChild? row23830Orientation.signs box23830_10_gram54_run0 0 0 1 11 (107953593982036) true = box23830_10_gram54_right := by decide +kernel

private def box23830_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram54_left.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a04164b0b690a296a276a1b476a4a1649043764294b064b061b0b6906490ba40a9409240742042539043a072703294b0a2439043a3724351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_10_gram55_run0 : Option (Grid 12) := box23830_10_gram55_run0Rows.map Grid.ofRows
private theorem box23830_10_gram55_run0_eq : (box23830_10_gram54_left.bind (run row23830Orientation.signs 32 0x60a4a072a0b1a04164b0b690a296a276a1b476a4a1649043764294b064b061b0b6906490ba40a9409240742042539043a072703294b0a2439043a3724351405194b03240425354b1b051)) = box23830_10_gram55_run0 := by decide +kernel

private def box23830_10_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram55_run0.bind (run row23830Orientation.signs 5 0x60a4a072a0b1a04164b0))).map Grid.toRows)
private def box23830_10_gram55_run32 : Option (Grid 12) := box23830_10_gram55_run32Rows.map Grid.ofRows
private theorem box23830_10_gram55_run32_eq : (box23830_10_gram55_run0.bind (run row23830Orientation.signs 5 0x60a4a072a0b1a04164b0)) = box23830_10_gram55_run32 := by decide +kernel

private theorem box23830_10_gram55_run : box23830_10_gram54_left.bind (run row23830Orientation.signs 37 0x60a4a072a0b1a04164b0b690a296a276a1b476a4a1649043764294b064b061b0b6906490ba40a9409240742042539043a072703294b0a2439043a3724351405194b03240425354b1b051) = box23830_10_gram55_run32 :=
  run_from_eq row23830Orientation.signs 32 5 0x60a4a072a0b1a04164b0b690a296a276a1b476a4a1649043764294b064b061b0b6906490ba40a9409240742042539043a072703294b0a2439043a3724351405194b03240425354b1b051 box23830_10_gram55_run0_eq (box23830_10_gram55_run32_eq)

def box23830_10_gram55 : Tree 12 := .close 37 0x60a4a072a0b1a04164b0b690a296a276a1b476a4a1649043764294b064b061b0b6906490ba40a9409240742042539043a072703294b0a2439043a3724351405194b03240425354b1b051
private theorem box23830_10_gram55_checked : box23830_10_gram55.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram54_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram55_run (by decide +kernel)

private def box23830_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram54_right.bind (run row23830Orientation.signs 15 0x94a664b0b690a9409043a072703294b0a243904343514051425354b1b051))).map Grid.toRows)
private def box23830_10_gram56_run0 : Option (Grid 12) := box23830_10_gram56_run0Rows.map Grid.ofRows
private theorem box23830_10_gram56_run0_eq : (box23830_10_gram54_right.bind (run row23830Orientation.signs 15 0x94a664b0b690a9409043a072703294b0a243904343514051425354b1b051)) = box23830_10_gram56_run0 := by decide +kernel

private theorem box23830_10_gram56_run : box23830_10_gram54_right.bind (run row23830Orientation.signs 15 0x94a664b0b690a9409043a072703294b0a243904343514051425354b1b051) = box23830_10_gram56_run0 :=
  box23830_10_gram56_run0_eq

def box23830_10_gram56 : Tree 12 := .close 15 0x94a664b0b690a9409043a072703294b0a243904343514051425354b1b051
private theorem box23830_10_gram56_checked : box23830_10_gram56.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram56_run (by decide +kernel)

def box23830_10_gram54 : Tree 12 := .split 14 0xa372a243a372ba94a394425394b0321073854351b051405121505310 1 11 (107953593982036) box23830_10_gram55 box23830_10_gram56
private theorem box23830_10_gram54_checked : box23830_10_gram54.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box23830_10_gram54_run box23830_10_gram54_left_eq box23830_10_gram54_right_eq box23830_10_gram55_checked box23830_10_gram56_checked

private def box23830_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram53_right.bind (run row23830Orientation.signs 13 0xa243a3723240425332107385a394908380534351405121505310))).map Grid.toRows)
private def box23830_10_gram57_run0 : Option (Grid 12) := box23830_10_gram57_run0Rows.map Grid.ofRows
private theorem box23830_10_gram57_run0_eq : (box23830_10_gram53_right.bind (run row23830Orientation.signs 13 0xa243a3723240425332107385a394908380534351405121505310)) = box23830_10_gram57_run0 := by decide +kernel

private theorem box23830_10_gram57_run : box23830_10_gram53_right.bind (run row23830Orientation.signs 13 0xa243a3723240425332107385a394908380534351405121505310) = box23830_10_gram57_run0 :=
  box23830_10_gram57_run0_eq

private def box23830_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram57_run0 0 0 1 11 (107953593982036) false).map Grid.toRows)
private def box23830_10_gram57_left : Option (Grid 12) := box23830_10_gram57_leftRows.map Grid.ofRows
private theorem box23830_10_gram57_left_eq : splitChild? row23830Orientation.signs box23830_10_gram57_run0 0 0 1 11 (107953593982036) false = box23830_10_gram57_left := by decide +kernel

private def box23830_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23830Orientation.signs box23830_10_gram57_run0 0 0 1 11 (107953593982036) true).map Grid.toRows)
private def box23830_10_gram57_right : Option (Grid 12) := box23830_10_gram57_rightRows.map Grid.ofRows
private theorem box23830_10_gram57_right_eq : splitChild? row23830Orientation.signs box23830_10_gram57_run0 0 0 1 11 (107953593982036) true = box23830_10_gram57_right := by decide +kernel

private def box23830_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram57_left.bind (run row23830Orientation.signs 32 0x5042543240513240542042a774a6a296a27676a47652654164b061b0b690a9409240742064a774a676a442539043a0727652654194b064b061b0b6906490324074204253a2439043a37270324351405194b03240425354b1b051))).map Grid.toRows)
private def box23830_10_gram58_run0 : Option (Grid 12) := box23830_10_gram58_run0Rows.map Grid.ofRows
private theorem box23830_10_gram58_run0_eq : (box23830_10_gram57_left.bind (run row23830Orientation.signs 32 0x5042543240513240542042a774a6a296a27676a47652654164b061b0b690a9409240742064a774a676a442539043a0727652654194b064b061b0b6906490324074204253a2439043a37270324351405194b03240425354b1b051)) = box23830_10_gram58_run0 := by decide +kernel

private def box23830_10_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram58_run0.bind (run row23830Orientation.signs 13 0x5042543240513240542042a774a6a296a27676a47652654164b0))).map Grid.toRows)
private def box23830_10_gram58_run32 : Option (Grid 12) := box23830_10_gram58_run32Rows.map Grid.ofRows
private theorem box23830_10_gram58_run32_eq : (box23830_10_gram58_run0.bind (run row23830Orientation.signs 13 0x5042543240513240542042a774a6a296a27676a47652654164b0)) = box23830_10_gram58_run32 := by decide +kernel

private theorem box23830_10_gram58_run : box23830_10_gram57_left.bind (run row23830Orientation.signs 45 0x5042543240513240542042a774a6a296a27676a47652654164b061b0b690a9409240742064a774a676a442539043a0727652654194b064b061b0b6906490324074204253a2439043a37270324351405194b03240425354b1b051) = box23830_10_gram58_run32 :=
  run_from_eq row23830Orientation.signs 32 13 0x5042543240513240542042a774a6a296a27676a47652654164b061b0b690a9409240742064a774a676a442539043a0727652654194b064b061b0b6906490324074204253a2439043a37270324351405194b03240425354b1b051 box23830_10_gram58_run0_eq (box23830_10_gram58_run32_eq)

def box23830_10_gram58 : Tree 12 := .close 45 0x5042543240513240542042a774a6a296a27676a47652654164b061b0b690a9409240742064a774a676a442539043a0727652654194b064b061b0b6906490324074204253a2439043a37270324351405194b03240425354b1b051
private theorem box23830_10_gram58_checked : box23830_10_gram58.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram57_left = true :=
  Tree.checkToFrom_close_eq box23830_10_gram58_run (by decide +kernel)

private def box23830_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23830_10_gram57_right.bind (run row23830Orientation.signs 16 0x94a66490a9409043a072703294b0a2439043a3724351405194b0425354b1b051))).map Grid.toRows)
private def box23830_10_gram59_run0 : Option (Grid 12) := box23830_10_gram59_run0Rows.map Grid.ofRows
private theorem box23830_10_gram59_run0_eq : (box23830_10_gram57_right.bind (run row23830Orientation.signs 16 0x94a66490a9409043a072703294b0a2439043a3724351405194b0425354b1b051)) = box23830_10_gram59_run0 := by decide +kernel

private theorem box23830_10_gram59_run : box23830_10_gram57_right.bind (run row23830Orientation.signs 16 0x94a66490a9409043a072703294b0a2439043a3724351405194b0425354b1b051) = box23830_10_gram59_run0 :=
  box23830_10_gram59_run0_eq

def box23830_10_gram59 : Tree 12 := .close 16 0x94a66490a9409043a072703294b0a2439043a3724351405194b0425354b1b051
private theorem box23830_10_gram59_checked : box23830_10_gram59.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram57_right = true :=
  Tree.checkToFrom_close_eq box23830_10_gram59_run (by decide +kernel)

def box23830_10_gram57 : Tree 12 := .split 13 0xa243a3723240425332107385a394908380534351405121505310 1 11 (107953593982036) box23830_10_gram58 box23830_10_gram59
private theorem box23830_10_gram57_checked : box23830_10_gram57.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram57_run box23830_10_gram57_left_eq box23830_10_gram57_right_eq box23830_10_gram58_checked box23830_10_gram59_checked

def box23830_10_gram53 : Tree 12 := .split 2 0x98b154b1 0 5 (197108018355788) box23830_10_gram54 box23830_10_gram57
private theorem box23830_10_gram53_checked : box23830_10_gram53.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram45_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram53_run box23830_10_gram53_left_eq box23830_10_gram53_right_eq box23830_10_gram54_checked box23830_10_gram57_checked

def box23830_10_gram45 : Tree 12 := .split 0 0x0 1 11 (102383735640850) box23830_10_gram46 box23830_10_gram53
private theorem box23830_10_gram45_checked : box23830_10_gram45.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram45_run box23830_10_gram45_left_eq box23830_10_gram45_right_eq box23830_10_gram46_checked box23830_10_gram53_checked

def box23830_10_gram31 : Tree 12 := .split 0 0x0 0 5 (186364358596802) box23830_10_gram32 box23830_10_gram45
theorem box23830_10_gram31_checked : box23830_10_gram31.checkToFrom row23830Orientation.signs (fun _ => false) box23830_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box23830_10_gram31_run box23830_10_gram31_left_eq box23830_10_gram31_right_eq box23830_10_gram32_checked box23830_10_gram45_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
