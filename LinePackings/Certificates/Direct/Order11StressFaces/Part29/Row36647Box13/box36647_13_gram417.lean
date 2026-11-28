module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_13_gram417_run : box36647_13_gram357_right.bind (run row36647Orientation.signs 0 0x0) = box36647_13_gram357_right :=
  run_from_zero row36647Orientation.signs 0 box36647_13_gram357_right

private def box36647_13_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram357_right 0 0 5 6 (125969007956762) false).map Grid.toRows)
private def box36647_13_gram417_left : Option (Grid 11) := box36647_13_gram417_leftRows.map Grid.ofRows
private theorem box36647_13_gram417_left_eq : splitChild? row36647Orientation.signs box36647_13_gram357_right 0 0 5 6 (125969007956762) false = box36647_13_gram417_left := by decide +kernel

private def box36647_13_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram357_right 0 0 5 6 (125969007956762) true).map Grid.toRows)
private def box36647_13_gram417_right : Option (Grid 11) := box36647_13_gram417_rightRows.map Grid.ofRows
private theorem box36647_13_gram417_right_eq : splitChild? row36647Orientation.signs box36647_13_gram357_right 0 0 5 6 (125969007956762) true = box36647_13_gram417_right := by decide +kernel

private def box36647_13_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram417_left.bind (run row36647Orientation.signs 8 0xa05250612165615221a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_13_gram418_run0 : Option (Grid 11) := box36647_13_gram418_run0Rows.map Grid.ofRows
private theorem box36647_13_gram418_run0_eq : (box36647_13_gram417_left.bind (run row36647Orientation.signs 8 0xa05250612165615221a642656194915442a6a2659564)) = box36647_13_gram418_run0 := by decide +kernel

private def box36647_13_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram418_run0.bind (run row36647Orientation.signs 3 0xa05250612165))).map Grid.toRows)
private def box36647_13_gram418_run8 : Option (Grid 11) := box36647_13_gram418_run8Rows.map Grid.ofRows
private theorem box36647_13_gram418_run8_eq : (box36647_13_gram418_run0.bind (run row36647Orientation.signs 3 0xa05250612165)) = box36647_13_gram418_run8 := by decide +kernel

private theorem box36647_13_gram418_run : box36647_13_gram417_left.bind (run row36647Orientation.signs 11 0xa05250612165615221a642656194915442a6a2659564) = box36647_13_gram418_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0xa05250612165615221a642656194915442a6a2659564 box36647_13_gram418_run0_eq (box36647_13_gram418_run8_eq)

private def box36647_13_gram418_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram418_run8 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram418_left : Option (Grid 11) := box36647_13_gram418_leftRows.map Grid.ofRows
private theorem box36647_13_gram418_left_eq : splitChild? row36647Orientation.signs box36647_13_gram418_run8 0 0 4 5 (39324364909651) false = box36647_13_gram418_left := by decide +kernel

private def box36647_13_gram418_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram418_run8 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram418_right : Option (Grid 11) := box36647_13_gram418_rightRows.map Grid.ofRows
private theorem box36647_13_gram418_right_eq : splitChild? row36647Orientation.signs box36647_13_gram418_run8 0 0 4 5 (39324364909651) true = box36647_13_gram418_right := by decide +kernel

private def box36647_13_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram418_left.bind (run row36647Orientation.signs 8 0x4051502191542154a4654265956464524251))).map Grid.toRows)
private def box36647_13_gram419_run0 : Option (Grid 11) := box36647_13_gram419_run0Rows.map Grid.ofRows
private theorem box36647_13_gram419_run0_eq : (box36647_13_gram418_left.bind (run row36647Orientation.signs 8 0x4051502191542154a4654265956464524251)) = box36647_13_gram419_run0 := by decide +kernel

private def box36647_13_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram419_run0.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_13_gram419_run8 : Option (Grid 11) := box36647_13_gram419_run8Rows.map Grid.ofRows
private theorem box36647_13_gram419_run8_eq : (box36647_13_gram419_run0.bind (run row36647Orientation.signs 1 0x4051)) = box36647_13_gram419_run8 := by decide +kernel

private theorem box36647_13_gram419_run : box36647_13_gram418_left.bind (run row36647Orientation.signs 9 0x4051502191542154a4654265956464524251) = box36647_13_gram419_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4051502191542154a4654265956464524251 box36647_13_gram419_run0_eq (box36647_13_gram419_run8_eq)

private def box36647_13_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram419_run8 0 0 5 6 (113591201807175) false).map Grid.toRows)
private def box36647_13_gram419_left : Option (Grid 11) := box36647_13_gram419_leftRows.map Grid.ofRows
private theorem box36647_13_gram419_left_eq : splitChild? row36647Orientation.signs box36647_13_gram419_run8 0 0 5 6 (113591201807175) false = box36647_13_gram419_left := by decide +kernel

private def box36647_13_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram419_run8 0 0 5 6 (113591201807175) true).map Grid.toRows)
private def box36647_13_gram419_right : Option (Grid 11) := box36647_13_gram419_rightRows.map Grid.ofRows
private theorem box36647_13_gram419_right_eq : splitChild? row36647Orientation.signs box36647_13_gram419_run8 0 0 5 6 (113591201807175) true = box36647_13_gram419_right := by decide +kernel

private def box36647_13_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram419_left.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a4869481949864956491646154645261526052))).map Grid.toRows)
private def box36647_13_gram420_run0 : Option (Grid 11) := box36647_13_gram420_run0Rows.map Grid.ofRows
private theorem box36647_13_gram420_run0_eq : (box36647_13_gram419_left.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a4869481949864956491646154645261526052)) = box36647_13_gram420_run0 := by decide +kernel

private def box36647_13_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram420_run0.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a48694))).map Grid.toRows)
private def box36647_13_gram420_run8 : Option (Grid 11) := box36647_13_gram420_run8Rows.map Grid.ofRows
private theorem box36647_13_gram420_run8_eq : (box36647_13_gram420_run0.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a48694)) = box36647_13_gram420_run8 := by decide +kernel

private def box36647_13_gram420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram420_run8.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021))).map Grid.toRows)
private def box36647_13_gram420_run16 : Option (Grid 11) := box36647_13_gram420_run16Rows.map Grid.ofRows
private theorem box36647_13_gram420_run16_eq : (box36647_13_gram420_run8.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021)) = box36647_13_gram420_run16 := by decide +kernel

private def box36647_13_gram420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram420_run16.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a45264526052))).map Grid.toRows)
private def box36647_13_gram420_run24 : Option (Grid 11) := box36647_13_gram420_run24Rows.map Grid.ofRows
private theorem box36647_13_gram420_run24_eq : (box36647_13_gram420_run16.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a45264526052)) = box36647_13_gram420_run24 := by decide +kernel

private def box36647_13_gram420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram420_run24.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a9649864))).map Grid.toRows)
private def box36647_13_gram420_run32 : Option (Grid 11) := box36647_13_gram420_run32Rows.map Grid.ofRows
private theorem box36647_13_gram420_run32_eq : (box36647_13_gram420_run24.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a9649864)) = box36647_13_gram420_run32 := by decide +kernel

private def box36647_13_gram420_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram420_run32.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a6))).map Grid.toRows)
private def box36647_13_gram420_run40 : Option (Grid 11) := box36647_13_gram420_run40Rows.map Grid.ofRows
private theorem box36647_13_gram420_run40_eq : (box36647_13_gram420_run32.bind (run row36647Orientation.signs 8 0x50979075708380738742954190415021821080a982a6)) = box36647_13_gram420_run40 := by decide +kernel

private def box36647_13_gram420_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram420_run40.bind (run row36647Orientation.signs 3 0x509790757083))).map Grid.toRows)
private def box36647_13_gram420_run48 : Option (Grid 11) := box36647_13_gram420_run48Rows.map Grid.ofRows
private theorem box36647_13_gram420_run48_eq : (box36647_13_gram420_run40.bind (run row36647Orientation.signs 3 0x509790757083)) = box36647_13_gram420_run48 := by decide +kernel

private theorem box36647_13_gram420_run : box36647_13_gram419_left.bind (run row36647Orientation.signs 51 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a4869481949864956491646154645261526052) = box36647_13_gram420_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a4869481949864956491646154645261526052 box36647_13_gram420_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a48694 box36647_13_gram420_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021 box36647_13_gram420_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a45264526052 box36647_13_gram420_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a9649864 box36647_13_gram420_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x50979075708380738742954190415021821080a982a6 box36647_13_gram420_run40_eq (box36647_13_gram420_run48_eq))))))

def box36647_13_gram420 : Tree 11 := .close 51 0x50979075708380738742954190415021821080a982a642a681a621a6749580658194a964986495649164725491546154a4526452605286a190a1a961a061405195419041a021502121a67495a2654265a16586a4869481949864956491646154645261526052
private theorem box36647_13_gram420_checked : box36647_13_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram419_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram420_run (by decide +kernel)

private def box36647_13_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram419_right.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a165216586a48694819498649164615464526152))).map Grid.toRows)
private def box36647_13_gram421_run0 : Option (Grid 11) := box36647_13_gram421_run0Rows.map Grid.ofRows
private theorem box36647_13_gram421_run0_eq : (box36647_13_gram419_right.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a165216586a48694819498649164615464526152)) = box36647_13_gram421_run0 := by decide +kernel

private def box36647_13_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram421_run0.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a1652165))).map Grid.toRows)
private def box36647_13_gram421_run8 : Option (Grid 11) := box36647_13_gram421_run8Rows.map Grid.ofRows
private theorem box36647_13_gram421_run8_eq : (box36647_13_gram421_run0.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a1652165)) = box36647_13_gram421_run8 := by decide +kernel

private def box36647_13_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram421_run8.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a061))).map Grid.toRows)
private def box36647_13_gram421_run16 : Option (Grid 11) := box36647_13_gram421_run16Rows.map Grid.ofRows
private theorem box36647_13_gram421_run16_eq : (box36647_13_gram421_run8.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a061)) = box36647_13_gram421_run16 := by decide +kernel

private def box36647_13_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram421_run16.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564))).map Grid.toRows)
private def box36647_13_gram421_run24 : Option (Grid 11) := box36647_13_gram421_run24Rows.map Grid.ofRows
private theorem box36647_13_gram421_run24_eq : (box36647_13_gram421_run16.bind (run row36647Orientation.signs 8 0xa210a098a265a16521658065a96498648564)) = box36647_13_gram421_run24 := by decide +kernel

private def box36647_13_gram421_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram421_run24.bind (run row36647Orientation.signs 1 0xa210))).map Grid.toRows)
private def box36647_13_gram421_run32 : Option (Grid 11) := box36647_13_gram421_run32Rows.map Grid.ofRows
private theorem box36647_13_gram421_run32_eq : (box36647_13_gram421_run24.bind (run row36647Orientation.signs 1 0xa210)) = box36647_13_gram421_run32 := by decide +kernel

private theorem box36647_13_gram421_run : box36647_13_gram419_right.bind (run row36647Orientation.signs 33 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a165216586a48694819498649164615464526152) = box36647_13_gram421_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a165216586a48694819498649164615464526152 box36647_13_gram421_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a1652165 box36647_13_gram421_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a061 box36647_13_gram421_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa210a098a265a16521658065a96498648564 box36647_13_gram421_run24_eq (box36647_13_gram421_run32_eq))))

def box36647_13_gram421 : Tree 11 := .close 33 0xa210a098a265a16521658065a96498648564a4526452605286a190a1a961a461a06165419041a0215021a2654265a165216586a48694819498649164615464526152
private theorem box36647_13_gram421_checked : box36647_13_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram419_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram421_run (by decide +kernel)

def box36647_13_gram419 : Tree 11 := .split 9 0x4051502191542154a4654265956464524251 5 6 (113591201807175) box36647_13_gram420 box36647_13_gram421
private theorem box36647_13_gram419_checked : box36647_13_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram418_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram419_run box36647_13_gram419_left_eq box36647_13_gram419_right_eq box36647_13_gram420_checked box36647_13_gram421_checked

private def box36647_13_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram418_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_13_gram422_run0 : Option (Grid 11) := box36647_13_gram422_run0Rows.map Grid.ofRows
private theorem box36647_13_gram422_run0_eq : (box36647_13_gram418_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_13_gram422_run0 := by decide +kernel

private theorem box36647_13_gram422_run : box36647_13_gram418_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_13_gram422_run0 :=
  box36647_13_gram422_run0_eq

def box36647_13_gram422 : Tree 11 := .close 2 0x65424251
private theorem box36647_13_gram422_checked : box36647_13_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram418_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram422_run (by decide +kernel)

def box36647_13_gram418 : Tree 11 := .split 11 0xa05250612165615221a642656194915442a6a2659564 4 5 (39324364909651) box36647_13_gram419 box36647_13_gram422
private theorem box36647_13_gram418_checked : box36647_13_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram417_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram418_run box36647_13_gram418_left_eq box36647_13_gram418_right_eq box36647_13_gram419_checked box36647_13_gram422_checked

private def box36647_13_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram417_right.bind (run row36647Orientation.signs 8 0x21a6426561949154615242a621a5a2659564))).map Grid.toRows)
private def box36647_13_gram423_run0 : Option (Grid 11) := box36647_13_gram423_run0Rows.map Grid.ofRows
private theorem box36647_13_gram423_run0_eq : (box36647_13_gram417_right.bind (run row36647Orientation.signs 8 0x21a6426561949154615242a621a5a2659564)) = box36647_13_gram423_run0 := by decide +kernel

private def box36647_13_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram423_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_13_gram423_run8 : Option (Grid 11) := box36647_13_gram423_run8Rows.map Grid.ofRows
private theorem box36647_13_gram423_run8_eq : (box36647_13_gram423_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_13_gram423_run8 := by decide +kernel

private theorem box36647_13_gram423_run : box36647_13_gram417_right.bind (run row36647Orientation.signs 9 0x21a6426561949154615242a621a5a2659564) = box36647_13_gram423_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a6426561949154615242a621a5a2659564 box36647_13_gram423_run0_eq (box36647_13_gram423_run8_eq)

private def box36647_13_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram423_run8 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram423_left : Option (Grid 11) := box36647_13_gram423_leftRows.map Grid.ofRows
private theorem box36647_13_gram423_left_eq : splitChild? row36647Orientation.signs box36647_13_gram423_run8 0 0 4 5 (39324364909651) false = box36647_13_gram423_left := by decide +kernel

private def box36647_13_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram423_run8 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram423_right : Option (Grid 11) := box36647_13_gram423_rightRows.map Grid.ofRows
private theorem box36647_13_gram423_right_eq : splitChild? row36647Orientation.signs box36647_13_gram423_run8 0 0 4 5 (39324364909651) true = box36647_13_gram423_right := by decide +kernel

private def box36647_13_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram423_left.bind (run row36647Orientation.signs 8 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154615221a6a46542656194a96495649154))).map Grid.toRows)
private def box36647_13_gram424_run0 : Option (Grid 11) := box36647_13_gram424_run0Rows.map Grid.ofRows
private theorem box36647_13_gram424_run0_eq : (box36647_13_gram423_left.bind (run row36647Orientation.signs 8 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154615221a6a46542656194a96495649154)) = box36647_13_gram424_run0 := by decide +kernel

private def box36647_13_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram424_run0.bind (run row36647Orientation.signs 8 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154))).map Grid.toRows)
private def box36647_13_gram424_run8 : Option (Grid 11) := box36647_13_gram424_run8Rows.map Grid.ofRows
private theorem box36647_13_gram424_run8_eq : (box36647_13_gram424_run0.bind (run row36647Orientation.signs 8 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154)) = box36647_13_gram424_run8 := by decide +kernel

private def box36647_13_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram424_run8.bind (run row36647Orientation.signs 8 0x804181a9a96191546152405150219864956461542154a062a452))).map Grid.toRows)
private def box36647_13_gram424_run16 : Option (Grid 11) := box36647_13_gram424_run16Rows.map Grid.ofRows
private theorem box36647_13_gram424_run16_eq : (box36647_13_gram424_run8.bind (run row36647Orientation.signs 8 0x804181a9a96191546152405150219864956461542154a062a452)) = box36647_13_gram424_run16 := by decide +kernel

private def box36647_13_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram424_run16.bind (run row36647Orientation.signs 5 0x804181a9a96191546152))).map Grid.toRows)
private def box36647_13_gram424_run24 : Option (Grid 11) := box36647_13_gram424_run24Rows.map Grid.ofRows
private theorem box36647_13_gram424_run24_eq : (box36647_13_gram424_run16.bind (run row36647Orientation.signs 5 0x804181a9a96191546152)) = box36647_13_gram424_run24 := by decide +kernel

private theorem box36647_13_gram424_run : box36647_13_gram423_left.bind (run row36647Orientation.signs 29 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154615221a6a46542656194a96495649154) = box36647_13_gram424_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154615221a6a46542656194a96495649154 box36647_13_gram424_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154 box36647_13_gram424_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x804181a9a96191546152405150219864956461542154a062a452 box36647_13_gram424_run16_eq (box36647_13_gram424_run24_eq)))

private def box36647_13_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram424_run24 0 0 5 6 (138346814106349) false).map Grid.toRows)
private def box36647_13_gram424_left : Option (Grid 11) := box36647_13_gram424_leftRows.map Grid.ofRows
private theorem box36647_13_gram424_left_eq : splitChild? row36647Orientation.signs box36647_13_gram424_run24 0 0 5 6 (138346814106349) false = box36647_13_gram424_left := by decide +kernel

private def box36647_13_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram424_run24 0 0 5 6 (138346814106349) true).map Grid.toRows)
private def box36647_13_gram424_right : Option (Grid 11) := box36647_13_gram424_rightRows.map Grid.ofRows
private theorem box36647_13_gram424_right_eq : splitChild? row36647Orientation.signs box36647_13_gram424_run24 0 0 5 6 (138346814106349) true = box36647_13_gram424_right := by decide +kernel

private def box36647_13_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram424_left.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a4869481949864956491646154645261526052))).map Grid.toRows)
private def box36647_13_gram425_run0 : Option (Grid 11) := box36647_13_gram425_run0Rows.map Grid.ofRows
private theorem box36647_13_gram425_run0_eq : (box36647_13_gram424_left.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a4869481949864956491646154645261526052)) = box36647_13_gram425_run0 := by decide +kernel

private def box36647_13_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram425_run0.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a48694))).map Grid.toRows)
private def box36647_13_gram425_run8 : Option (Grid 11) := box36647_13_gram425_run8Rows.map Grid.ofRows
private theorem box36647_13_gram425_run8_eq : (box36647_13_gram425_run0.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a48694)) = box36647_13_gram425_run8 := by decide +kernel

private def box36647_13_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram425_run8.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a9))).map Grid.toRows)
private def box36647_13_gram425_run16 : Option (Grid 11) := box36647_13_gram425_run16Rows.map Grid.ofRows
private theorem box36647_13_gram425_run16_eq : (box36647_13_gram425_run8.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a9)) = box36647_13_gram425_run16 := by decide +kernel

private def box36647_13_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram425_run16.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a9615061))).map Grid.toRows)
private def box36647_13_gram425_run24 : Option (Grid 11) := box36647_13_gram425_run24Rows.map Grid.ofRows
private theorem box36647_13_gram425_run24_eq : (box36647_13_gram425_run16.bind (run row36647Orientation.signs 8 0xa0988095907598649564856470836452874286a190a1a9615061)) = box36647_13_gram425_run24 := by decide +kernel

private def box36647_13_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram425_run24.bind (run row36647Orientation.signs 5 0xa0988095907598649564))).map Grid.toRows)
private def box36647_13_gram425_run32 : Option (Grid 11) := box36647_13_gram425_run32Rows.map Grid.ofRows
private theorem box36647_13_gram425_run32_eq : (box36647_13_gram425_run24.bind (run row36647Orientation.signs 5 0xa0988095907598649564)) = box36647_13_gram425_run32 := by decide +kernel

private theorem box36647_13_gram425_run : box36647_13_gram424_left.bind (run row36647Orientation.signs 37 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a4869481949864956491646154645261526052) = box36647_13_gram425_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a4869481949864956491646154645261526052 box36647_13_gram425_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a48694 box36647_13_gram425_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a9 box36647_13_gram425_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa0988095907598649564856470836452874286a190a1a9615061 box36647_13_gram425_run24_eq (box36647_13_gram425_run32_eq))))

def box36647_13_gram425 : Tree 11 := .close 37 0xa0988095907598649564856470836452874286a190a1a96150619541654190418041a0215021821082a981a67495a2654265a165216586a4869481949864956491646154645261526052
private theorem box36647_13_gram425_checked : box36647_13_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram424_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram425_run (by decide +kernel)

private def box36647_13_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram424_right.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a486949564916461546452615260525061))).map Grid.toRows)
private def box36647_13_gram426_run0 : Option (Grid 11) := box36647_13_gram426_run0Rows.map Grid.ofRows
private theorem box36647_13_gram426_run0_eq : (box36647_13_gram424_right.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a486949564916461546452615260525061)) = box36647_13_gram426_run0 := by decide +kernel

private def box36647_13_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram426_run0.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a4))).map Grid.toRows)
private def box36647_13_gram426_run8 : Option (Grid 11) := box36647_13_gram426_run8Rows.map Grid.ofRows
private theorem box36647_13_gram426_run8_eq : (box36647_13_gram426_run0.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a4)) = box36647_13_gram426_run8 := by decide +kernel

private def box36647_13_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram426_run8.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154a45264526152a461a061906150619541))).map Grid.toRows)
private def box36647_13_gram426_run16 : Option (Grid 11) := box36647_13_gram426_run16Rows.map Grid.ofRows
private theorem box36647_13_gram426_run16_eq : (box36647_13_gram426_run8.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154a45264526152a461a061906150619541)) = box36647_13_gram426_run16 := by decide +kernel

private def box36647_13_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram426_run16.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154))).map Grid.toRows)
private def box36647_13_gram426_run24 : Option (Grid 11) := box36647_13_gram426_run24Rows.map Grid.ofRows
private theorem box36647_13_gram426_run24_eq : (box36647_13_gram426_run16.bind (run row36647Orientation.signs 8 0x941090a840a8806586a48694a964916498549154)) = box36647_13_gram426_run24 := by decide +kernel

private def box36647_13_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram426_run24.bind (run row36647Orientation.signs 2 0x941090a8))).map Grid.toRows)
private def box36647_13_gram426_run32 : Option (Grid 11) := box36647_13_gram426_run32Rows.map Grid.ofRows
private theorem box36647_13_gram426_run32_eq : (box36647_13_gram426_run24.bind (run row36647Orientation.signs 2 0x941090a8)) = box36647_13_gram426_run32 := by decide +kernel

private theorem box36647_13_gram426_run : box36647_13_gram424_right.bind (run row36647Orientation.signs 34 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a486949564916461546452615260525061) = box36647_13_gram426_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a486949564916461546452615260525061 box36647_13_gram426_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a4 box36647_13_gram426_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x941090a840a8806586a48694a964916498549154a45264526152a461a061906150619541 box36647_13_gram426_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x941090a840a8806586a48694a964916498549154 box36647_13_gram426_run24_eq (box36647_13_gram426_run32_eq))))

def box36647_13_gram426 : Tree 11 := .close 34 0x941090a840a8806586a48694a964916498549154a45264526152a461a0619061506195416541904185a985a6a2654265a16586a486949564916461546452615260525061
private theorem box36647_13_gram426_checked : box36647_13_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram424_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram426_run (by decide +kernel)

def box36647_13_gram424 : Tree 11 := .split 29 0x804181a9a96191546152405150219864956461542154a062a45264526052425182a6216586a461949154615221a6a46542656194a96495649154 5 6 (138346814106349) box36647_13_gram425 box36647_13_gram426
private theorem box36647_13_gram424_checked : box36647_13_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram423_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram424_run box36647_13_gram424_left_eq box36647_13_gram424_right_eq box36647_13_gram425_checked box36647_13_gram426_checked

private def box36647_13_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram423_right.bind (run row36647Orientation.signs 8 0x5264645265424251426521656194915461526542425121a6426561949564915464524251))).map Grid.toRows)
private def box36647_13_gram427_run0 : Option (Grid 11) := box36647_13_gram427_run0Rows.map Grid.ofRows
private theorem box36647_13_gram427_run0_eq : (box36647_13_gram423_right.bind (run row36647Orientation.signs 8 0x5264645265424251426521656194915461526542425121a6426561949564915464524251)) = box36647_13_gram427_run0 := by decide +kernel

private def box36647_13_gram427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram427_run0.bind (run row36647Orientation.signs 8 0x5264645265424251426521656194915461526542))).map Grid.toRows)
private def box36647_13_gram427_run8 : Option (Grid 11) := box36647_13_gram427_run8Rows.map Grid.ofRows
private theorem box36647_13_gram427_run8_eq : (box36647_13_gram427_run0.bind (run row36647Orientation.signs 8 0x5264645265424251426521656194915461526542)) = box36647_13_gram427_run8 := by decide +kernel

private def box36647_13_gram427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram427_run8.bind (run row36647Orientation.signs 2 0x52646452))).map Grid.toRows)
private def box36647_13_gram427_run16 : Option (Grid 11) := box36647_13_gram427_run16Rows.map Grid.ofRows
private theorem box36647_13_gram427_run16_eq : (box36647_13_gram427_run8.bind (run row36647Orientation.signs 2 0x52646452)) = box36647_13_gram427_run16 := by decide +kernel

private theorem box36647_13_gram427_run : box36647_13_gram423_right.bind (run row36647Orientation.signs 18 0x5264645265424251426521656194915461526542425121a6426561949564915464524251) = box36647_13_gram427_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x5264645265424251426521656194915461526542425121a6426561949564915464524251 box36647_13_gram427_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x5264645265424251426521656194915461526542 box36647_13_gram427_run8_eq (box36647_13_gram427_run16_eq))

def box36647_13_gram427 : Tree 11 := .close 18 0x5264645265424251426521656194915461526542425121a6426561949564915464524251
private theorem box36647_13_gram427_checked : box36647_13_gram427.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram423_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram427_run (by decide +kernel)

def box36647_13_gram423 : Tree 11 := .split 9 0x21a6426561949154615242a621a5a2659564 4 5 (39324364909651) box36647_13_gram424 box36647_13_gram427
private theorem box36647_13_gram423_checked : box36647_13_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram417_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram423_run box36647_13_gram423_left_eq box36647_13_gram423_right_eq box36647_13_gram424_checked box36647_13_gram427_checked

def box36647_13_gram417 : Tree 11 := .split 0 0x0 5 6 (125969007956762) box36647_13_gram418 box36647_13_gram423
theorem box36647_13_gram417_checked : box36647_13_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram357_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram417_run box36647_13_gram417_left_eq box36647_13_gram417_right_eq box36647_13_gram418_checked box36647_13_gram423_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
