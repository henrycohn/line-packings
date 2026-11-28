module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram227_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_7_gram228_run0 : Option (Grid 11) := box36653_7_gram228_run0Rows.map Grid.ofRows
private theorem box36653_7_gram228_run0_eq : (box36653_7_gram227_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_7_gram228_run0 := by decide +kernel

private theorem box36653_7_gram228_run : box36653_7_gram227_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_7_gram228_run0 :=
  box36653_7_gram228_run0_eq

private def box36653_7_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram228_run0 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram228_left : Option (Grid 11) := box36653_7_gram228_leftRows.map Grid.ofRows
private theorem box36653_7_gram228_left_eq : splitChild? row36653Orientation.signs box36653_7_gram228_run0 0 0 5 8 (-45600282120600) false = box36653_7_gram228_left := by decide +kernel

private def box36653_7_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram228_run0 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram228_right : Option (Grid 11) := box36653_7_gram228_rightRows.map Grid.ofRows
private theorem box36653_7_gram228_right_eq : splitChild? row36653Orientation.signs box36653_7_gram228_run0 0 0 5 8 (-45600282120600) true = box36653_7_gram228_right := by decide +kernel

private def box36653_7_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram228_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram229_run0 : Option (Grid 11) := box36653_7_gram229_run0Rows.map Grid.ofRows
private theorem box36653_7_gram229_run0_eq : (box36653_7_gram228_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram229_run0 := by decide +kernel

private theorem box36653_7_gram229_run : box36653_7_gram228_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram229_run0 :=
  box36653_7_gram229_run0_eq

private def box36653_7_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram229_run0 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram229_left : Option (Grid 11) := box36653_7_gram229_leftRows.map Grid.ofRows
private theorem box36653_7_gram229_left_eq : splitChild? row36653Orientation.signs box36653_7_gram229_run0 0 0 0 8 (45600282120599) false = box36653_7_gram229_left := by decide +kernel

private def box36653_7_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram229_run0 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram229_right : Option (Grid 11) := box36653_7_gram229_rightRows.map Grid.ofRows
private theorem box36653_7_gram229_right_eq : splitChild? row36653Orientation.signs box36653_7_gram229_run0 0 0 0 8 (45600282120599) true = box36653_7_gram229_right := by decide +kernel

private def box36653_7_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram229_left.bind (run row36653Orientation.signs 8 0x53a8a380a085a0526032a285a0838250))).map Grid.toRows)
private def box36653_7_gram230_run0 : Option (Grid 11) := box36653_7_gram230_run0Rows.map Grid.ofRows
private theorem box36653_7_gram230_run0_eq : (box36653_7_gram229_left.bind (run row36653Orientation.signs 8 0x53a8a380a085a0526032a285a0838250)) = box36653_7_gram230_run0 := by decide +kernel

private theorem box36653_7_gram230_run : box36653_7_gram229_left.bind (run row36653Orientation.signs 8 0x53a8a380a085a0526032a285a0838250) = box36653_7_gram230_run0 :=
  box36653_7_gram230_run0_eq

private def box36653_7_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram230_run0 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram230_left : Option (Grid 11) := box36653_7_gram230_leftRows.map Grid.ofRows
private theorem box36653_7_gram230_left_eq : splitChild? row36653Orientation.signs box36653_7_gram230_run0 0 0 0 5 (121628468289456) false = box36653_7_gram230_left := by decide +kernel

private def box36653_7_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram230_run0 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram230_right : Option (Grid 11) := box36653_7_gram230_rightRows.map Grid.ofRows
private theorem box36653_7_gram230_right_eq : splitChild? row36653Orientation.signs box36653_7_gram230_run0 0 0 0 5 (121628468289456) true = box36653_7_gram230_right := by decide +kernel

private def box36653_7_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram230_left.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285a0856085658240813180825081502150))).map Grid.toRows)
private def box36653_7_gram231_run0 : Option (Grid 11) := box36653_7_gram231_run0Rows.map Grid.ofRows
private theorem box36653_7_gram231_run0_eq : (box36653_7_gram230_left.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285a0856085658240813180825081502150)) = box36653_7_gram231_run0 := by decide +kernel

private def box36653_7_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram231_run0.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285))).map Grid.toRows)
private def box36653_7_gram231_run8 : Option (Grid 11) := box36653_7_gram231_run8Rows.map Grid.ofRows
private theorem box36653_7_gram231_run8_eq : (box36653_7_gram231_run0.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285)) = box36653_7_gram231_run8 := by decide +kernel

private def box36653_7_gram231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram231_run8.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480))).map Grid.toRows)
private def box36653_7_gram231_run16 : Option (Grid 11) := box36653_7_gram231_run16Rows.map Grid.ofRows
private theorem box36653_7_gram231_run16_eq : (box36653_7_gram231_run8.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480)) = box36653_7_gram231_run16 := by decide +kernel

private def box36653_7_gram231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram231_run16.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a35265324051548064503150))).map Grid.toRows)
private def box36653_7_gram231_run24 : Option (Grid 11) := box36653_7_gram231_run24Rows.map Grid.ofRows
private theorem box36653_7_gram231_run24_eq : (box36653_7_gram231_run16.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a35265324051548064503150)) = box36653_7_gram231_run24 := by decide +kernel

private def box36653_7_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram231_run24.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685))).map Grid.toRows)
private def box36653_7_gram231_run32 : Option (Grid 11) := box36653_7_gram231_run32Rows.map Grid.ofRows
private theorem box36653_7_gram231_run32_eq : (box36653_7_gram231_run24.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685)) = box36653_7_gram231_run32 := by decide +kernel

private def box36653_7_gram231_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram231_run32.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a4608465326032))).map Grid.toRows)
private def box36653_7_gram231_run40 : Option (Grid 11) := box36653_7_gram231_run40Rows.map Grid.ofRows
private theorem box36653_7_gram231_run40_eq : (box36653_7_gram231_run32.bind (run row36653Orientation.signs 8 0x63414321438042302130612042864365316561a4608465326032)) = box36653_7_gram231_run40 := by decide +kernel

private def box36653_7_gram231_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram231_run40.bind (run row36653Orientation.signs 5 0x63414321438042302130))).map Grid.toRows)
private def box36653_7_gram231_run48 : Option (Grid 11) := box36653_7_gram231_run48Rows.map Grid.ofRows
private theorem box36653_7_gram231_run48_eq : (box36653_7_gram231_run40.bind (run row36653Orientation.signs 5 0x63414321438042302130)) = box36653_7_gram231_run48 := by decide +kernel

private theorem box36653_7_gram231_run : box36653_7_gram230_left.bind (run row36653Orientation.signs 53 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285a0856085658240813180825081502150) = box36653_7_gram231_run48 :=
  run_from_eq row36653Orientation.signs 8 45 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285a0856085658240813180825081502150 box36653_7_gram231_run0_eq (run_from_eq row36653Orientation.signs 8 37 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285 box36653_7_gram231_run8_eq (run_from_eq row36653Orientation.signs 8 29 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480 box36653_7_gram231_run16_eq (run_from_eq row36653Orientation.signs 8 21 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a35265324051548064503150 box36653_7_gram231_run24_eq (run_from_eq row36653Orientation.signs 8 13 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685 box36653_7_gram231_run32_eq (run_from_eq row36653Orientation.signs 8 5 0x63414321438042302130612042864365316561a4608465326032 box36653_7_gram231_run40_eq (box36653_7_gram231_run48_eq))))))

def box36653_7_gram231 : Tree 11 := .close 53 0x63414321438042302130612042864365316561a460846532603254a14051648054806450321053a8a685a1656184a352653240515480645031506120531053a8a6856085a36540515480a380a1806520532031203210a685a285a0856085658240813180825081502150
private theorem box36653_7_gram231_checked : box36653_7_gram231.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram230_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram231_run (by decide +kernel)

private def box36653_7_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram230_right.bind (run row36653Orientation.signs 8 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085658254a14081a1803180825081502150))).map Grid.toRows)
private def box36653_7_gram232_run0 : Option (Grid 11) := box36653_7_gram232_run0Rows.map Grid.ofRows
private theorem box36653_7_gram232_run0_eq : (box36653_7_gram230_right.bind (run row36653Orientation.signs 8 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085658254a14081a1803180825081502150)) = box36653_7_gram232_run0 := by decide +kernel

private def box36653_7_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram232_run0.bind (run row36653Orientation.signs 8 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085))).map Grid.toRows)
private def box36653_7_gram232_run8 : Option (Grid 11) := box36653_7_gram232_run8Rows.map Grid.ofRows
private theorem box36653_7_gram232_run8_eq : (box36653_7_gram232_run0.bind (run row36653Orientation.signs 8 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085)) = box36653_7_gram232_run8 := by decide +kernel

private def box36653_7_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram232_run8.bind (run row36653Orientation.signs 8 0x60526541542061204286618460846032425140515480645081404051))).map Grid.toRows)
private def box36653_7_gram232_run16 : Option (Grid 11) := box36653_7_gram232_run16Rows.map Grid.ofRows
private theorem box36653_7_gram232_run16_eq : (box36653_7_gram232_run8.bind (run row36653Orientation.signs 8 0x60526541542061204286618460846032425140515480645081404051)) = box36653_7_gram232_run16 := by decide +kernel

private def box36653_7_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram232_run16.bind (run row36653Orientation.signs 6 0x605265415420612042866184))).map Grid.toRows)
private def box36653_7_gram232_run24 : Option (Grid 11) := box36653_7_gram232_run24Rows.map Grid.ofRows
private theorem box36653_7_gram232_run24_eq : (box36653_7_gram232_run16.bind (run row36653Orientation.signs 6 0x605265415420612042866184)) = box36653_7_gram232_run24 := by decide +kernel

private theorem box36653_7_gram232_run : box36653_7_gram230_right.bind (run row36653Orientation.signs 30 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085658254a14081a1803180825081502150) = box36653_7_gram232_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085658254a14081a1803180825081502150 box36653_7_gram232_run0_eq (run_from_eq row36653Orientation.signs 8 14 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085 box36653_7_gram232_run8_eq (run_from_eq row36653Orientation.signs 8 6 0x60526541542061204286618460846032425140515480645081404051 box36653_7_gram232_run16_eq (box36653_7_gram232_run24_eq)))

def box36653_7_gram232 : Tree 11 := .close 30 0x6052654154206120428661846084603242514051548064508140405154806520608540515480652032106085658254a14081a1803180825081502150
private theorem box36653_7_gram232_checked : box36653_7_gram232.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram230_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram232_run (by decide +kernel)

def box36653_7_gram230 : Tree 11 := .split 8 0x53a8a380a085a0526032a285a0838250 0 5 (121628468289456) box36653_7_gram231 box36653_7_gram232
private theorem box36653_7_gram230_checked : box36653_7_gram230.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram229_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram230_run box36653_7_gram230_left_eq box36653_7_gram230_right_eq box36653_7_gram231_checked box36653_7_gram232_checked

private theorem box36653_7_gram233_run : box36653_7_gram229_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram229_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram229_right

private def box36653_7_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram229_right 0 0 0 5 (121628468289456) false).map Grid.toRows)
private def box36653_7_gram233_left : Option (Grid 11) := box36653_7_gram233_leftRows.map Grid.ofRows
private theorem box36653_7_gram233_left_eq : splitChild? row36653Orientation.signs box36653_7_gram229_right 0 0 0 5 (121628468289456) false = box36653_7_gram233_left := by decide +kernel

private def box36653_7_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram229_right 0 0 0 5 (121628468289456) true).map Grid.toRows)
private def box36653_7_gram233_right : Option (Grid 11) := box36653_7_gram233_rightRows.map Grid.ofRows
private theorem box36653_7_gram233_right_eq : splitChild? row36653Orientation.signs box36653_7_gram229_right 0 0 0 5 (121628468289456) true = box36653_7_gram233_right := by decide +kernel

private def box36653_7_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram233_left.bind (run row36653Orientation.signs 5 0x53103120318081502150))).map Grid.toRows)
private def box36653_7_gram234_run0 : Option (Grid 11) := box36653_7_gram234_run0Rows.map Grid.ofRows
private theorem box36653_7_gram234_run0_eq : (box36653_7_gram233_left.bind (run row36653Orientation.signs 5 0x53103120318081502150)) = box36653_7_gram234_run0 := by decide +kernel

private theorem box36653_7_gram234_run : box36653_7_gram233_left.bind (run row36653Orientation.signs 5 0x53103120318081502150) = box36653_7_gram234_run0 :=
  box36653_7_gram234_run0_eq

private def box36653_7_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram234_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram234_left : Option (Grid 11) := box36653_7_gram234_leftRows.map Grid.ofRows
private theorem box36653_7_gram234_left_eq : splitChild? row36653Orientation.signs box36653_7_gram234_run0 0 0 0 8 (70943010843551) false = box36653_7_gram234_left := by decide +kernel

private def box36653_7_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram234_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram234_right : Option (Grid 11) := box36653_7_gram234_rightRows.map Grid.ofRows
private theorem box36653_7_gram234_right_eq : splitChild? row36653Orientation.signs box36653_7_gram234_run0 0 0 0 8 (70943010843551) true = box36653_7_gram234_right := by decide +kernel

private def box36653_7_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram234_left.bind (run row36653Orientation.signs 8 0x853053a8a365a3844380a68565324051548032104081538031808150))).map Grid.toRows)
private def box36653_7_gram235_run0 : Option (Grid 11) := box36653_7_gram235_run0Rows.map Grid.ofRows
private theorem box36653_7_gram235_run0_eq : (box36653_7_gram234_left.bind (run row36653Orientation.signs 8 0x853053a8a365a3844380a68565324051548032104081538031808150)) = box36653_7_gram235_run0 := by decide +kernel

private def box36653_7_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram235_run0.bind (run row36653Orientation.signs 6 0x853053a8a365a3844380a685))).map Grid.toRows)
private def box36653_7_gram235_run8 : Option (Grid 11) := box36653_7_gram235_run8Rows.map Grid.ofRows
private theorem box36653_7_gram235_run8_eq : (box36653_7_gram235_run0.bind (run row36653Orientation.signs 6 0x853053a8a365a3844380a685)) = box36653_7_gram235_run8 := by decide +kernel

private theorem box36653_7_gram235_run : box36653_7_gram234_left.bind (run row36653Orientation.signs 14 0x853053a8a365a3844380a68565324051548032104081538031808150) = box36653_7_gram235_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x853053a8a365a3844380a68565324051548032104081538031808150 box36653_7_gram235_run0_eq (box36653_7_gram235_run8_eq)

def box36653_7_gram235 : Tree 11 := .close 14 0x853053a8a365a3844380a68565324051548032104081538031808150
private theorem box36653_7_gram235_checked : box36653_7_gram235.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram234_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram235_run (by decide +kernel)

private def box36653_7_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram234_right.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_7_gram236_run0 : Option (Grid 11) := box36653_7_gram236_run0Rows.map Grid.ofRows
private theorem box36653_7_gram236_run0_eq : (box36653_7_gram234_right.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_7_gram236_run0 := by decide +kernel

private theorem box36653_7_gram236_run : box36653_7_gram234_right.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_7_gram236_run0 :=
  box36653_7_gram236_run0_eq

private def box36653_7_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram236_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram236_left : Option (Grid 11) := box36653_7_gram236_leftRows.map Grid.ofRows
private theorem box36653_7_gram236_left_eq : splitChild? row36653Orientation.signs box36653_7_gram236_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram236_left := by decide +kernel

private def box36653_7_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram236_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram236_right : Option (Grid 11) := box36653_7_gram236_rightRows.map Grid.ofRows
private theorem box36653_7_gram236_right_eq : splitChild? row36653Orientation.signs box36653_7_gram236_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram236_right := by decide +kernel

private def box36653_7_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram236_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380))).map Grid.toRows)
private def box36653_7_gram237_run0 : Option (Grid 11) := box36653_7_gram237_run0Rows.map Grid.ofRows
private theorem box36653_7_gram237_run0_eq : (box36653_7_gram236_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380)) = box36653_7_gram237_run0 := by decide +kernel

private theorem box36653_7_gram237_run : box36653_7_gram236_left.bind (run row36653Orientation.signs 4 0xa083a350a0855380) = box36653_7_gram237_run0 :=
  box36653_7_gram237_run0_eq

def box36653_7_gram237 : Tree 11 := .close 4 0xa083a350a0855380
private theorem box36653_7_gram237_checked : box36653_7_gram237.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram236_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram237_run (by decide +kernel)

private def box36653_7_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram236_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_7_gram238_run0 : Option (Grid 11) := box36653_7_gram238_run0Rows.map Grid.ofRows
private theorem box36653_7_gram238_run0_eq : (box36653_7_gram236_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_7_gram238_run0 := by decide +kernel

private theorem box36653_7_gram238_run : box36653_7_gram236_right.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_7_gram238_run0 :=
  box36653_7_gram238_run0_eq

def box36653_7_gram238 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_7_gram238_checked : box36653_7_gram238.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram236_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram238_run (by decide +kernel)

def box36653_7_gram236 : Tree 11 := .split 3 0xa052a2858250 5 8 (-70943010843553) box36653_7_gram237 box36653_7_gram238
private theorem box36653_7_gram236_checked : box36653_7_gram236.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram234_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram236_run box36653_7_gram236_left_eq box36653_7_gram236_right_eq box36653_7_gram237_checked box36653_7_gram238_checked

def box36653_7_gram234 : Tree 11 := .split 5 0x53103120318081502150 0 8 (70943010843551) box36653_7_gram235 box36653_7_gram236
private theorem box36653_7_gram234_checked : box36653_7_gram234.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram233_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram234_run box36653_7_gram234_left_eq box36653_7_gram234_right_eq box36653_7_gram235_checked box36653_7_gram236_checked

private def box36653_7_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram233_right.bind (run row36653Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36653_7_gram239_run0 : Option (Grid 11) := box36653_7_gram239_run0Rows.map Grid.ofRows
private theorem box36653_7_gram239_run0_eq : (box36653_7_gram233_right.bind (run row36653Orientation.signs 1 0x4051)) = box36653_7_gram239_run0 := by decide +kernel

private theorem box36653_7_gram239_run : box36653_7_gram233_right.bind (run row36653Orientation.signs 1 0x4051) = box36653_7_gram239_run0 :=
  box36653_7_gram239_run0_eq

private def box36653_7_gram239_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram239_run0 0 0 0 8 (70943010843551) false).map Grid.toRows)
private def box36653_7_gram239_left : Option (Grid 11) := box36653_7_gram239_leftRows.map Grid.ofRows
private theorem box36653_7_gram239_left_eq : splitChild? row36653Orientation.signs box36653_7_gram239_run0 0 0 0 8 (70943010843551) false = box36653_7_gram239_left := by decide +kernel

private def box36653_7_gram239_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram239_run0 0 0 0 8 (70943010843551) true).map Grid.toRows)
private def box36653_7_gram239_right : Option (Grid 11) := box36653_7_gram239_rightRows.map Grid.ofRows
private theorem box36653_7_gram239_right_eq : splitChild? row36653Orientation.signs box36653_7_gram239_run0 0 0 0 8 (70943010843551) true = box36653_7_gram239_right := by decide +kernel

private def box36653_7_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram239_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285a083405154808250))).map Grid.toRows)
private def box36653_7_gram240_run0 : Option (Grid 11) := box36653_7_gram240_run0Rows.map Grid.ofRows
private theorem box36653_7_gram240_run0_eq : (box36653_7_gram239_left.bind (run row36653Orientation.signs 8 0x80a5a083a340a085a0524380a285a083405154808250)) = box36653_7_gram240_run0 := by decide +kernel

private def box36653_7_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram240_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340))).map Grid.toRows)
private def box36653_7_gram240_run8 : Option (Grid 11) := box36653_7_gram240_run8Rows.map Grid.ofRows
private theorem box36653_7_gram240_run8_eq : (box36653_7_gram240_run0.bind (run row36653Orientation.signs 3 0x80a5a083a340)) = box36653_7_gram240_run8 := by decide +kernel

private theorem box36653_7_gram240_run : box36653_7_gram239_left.bind (run row36653Orientation.signs 11 0x80a5a083a340a085a0524380a285a083405154808250) = box36653_7_gram240_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x80a5a083a340a085a0524380a285a083405154808250 box36653_7_gram240_run0_eq (box36653_7_gram240_run8_eq)

def box36653_7_gram240 : Tree 11 := .close 11 0x80a5a083a340a085a0524380a285a083405154808250
private theorem box36653_7_gram240_checked : box36653_7_gram240.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram239_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram240_run (by decide +kernel)

private def box36653_7_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram239_right.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_7_gram241_run0 : Option (Grid 11) := box36653_7_gram241_run0Rows.map Grid.ofRows
private theorem box36653_7_gram241_run0_eq : (box36653_7_gram239_right.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_7_gram241_run0 := by decide +kernel

private theorem box36653_7_gram241_run : box36653_7_gram239_right.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_7_gram241_run0 :=
  box36653_7_gram241_run0_eq

private def box36653_7_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram241_run0 0 0 5 8 (-70943010843553) false).map Grid.toRows)
private def box36653_7_gram241_left : Option (Grid 11) := box36653_7_gram241_leftRows.map Grid.ofRows
private theorem box36653_7_gram241_left_eq : splitChild? row36653Orientation.signs box36653_7_gram241_run0 0 0 5 8 (-70943010843553) false = box36653_7_gram241_left := by decide +kernel

private def box36653_7_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram241_run0 0 0 5 8 (-70943010843553) true).map Grid.toRows)
private def box36653_7_gram241_right : Option (Grid 11) := box36653_7_gram241_rightRows.map Grid.ofRows
private theorem box36653_7_gram241_right_eq : splitChild? row36653Orientation.signs box36653_7_gram241_run0 0 0 5 8 (-70943010843553) true = box36653_7_gram241_right := by decide +kernel

private def box36653_7_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram241_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250))).map Grid.toRows)
private def box36653_7_gram242_run0 : Option (Grid 11) := box36653_7_gram242_run0Rows.map Grid.ofRows
private theorem box36653_7_gram242_run0_eq : (box36653_7_gram241_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250)) = box36653_7_gram242_run0 := by decide +kernel

private theorem box36653_7_gram242_run : box36653_7_gram241_left.bind (run row36653Orientation.signs 8 0x80a5a083a350a085a052a28553808250) = box36653_7_gram242_run0 :=
  box36653_7_gram242_run0_eq

def box36653_7_gram242 : Tree 11 := .close 8 0x80a5a083a350a085a052a28553808250
private theorem box36653_7_gram242_checked : box36653_7_gram242.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram241_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram242_run (by decide +kernel)

private def box36653_7_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram241_right.bind (run row36653Orientation.signs 6 0x853053a8a384438040515480))).map Grid.toRows)
private def box36653_7_gram243_run0 : Option (Grid 11) := box36653_7_gram243_run0Rows.map Grid.ofRows
private theorem box36653_7_gram243_run0_eq : (box36653_7_gram241_right.bind (run row36653Orientation.signs 6 0x853053a8a384438040515480)) = box36653_7_gram243_run0 := by decide +kernel

private theorem box36653_7_gram243_run : box36653_7_gram241_right.bind (run row36653Orientation.signs 6 0x853053a8a384438040515480) = box36653_7_gram243_run0 :=
  box36653_7_gram243_run0_eq

def box36653_7_gram243 : Tree 11 := .close 6 0x853053a8a384438040515480
private theorem box36653_7_gram243_checked : box36653_7_gram243.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram241_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram243_run (by decide +kernel)

def box36653_7_gram241 : Tree 11 := .split 3 0x531031808150 5 8 (-70943010843553) box36653_7_gram242 box36653_7_gram243
private theorem box36653_7_gram241_checked : box36653_7_gram241.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram239_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram241_run box36653_7_gram241_left_eq box36653_7_gram241_right_eq box36653_7_gram242_checked box36653_7_gram243_checked

def box36653_7_gram239 : Tree 11 := .split 1 0x4051 0 8 (70943010843551) box36653_7_gram240 box36653_7_gram241
private theorem box36653_7_gram239_checked : box36653_7_gram239.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram233_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram239_run box36653_7_gram239_left_eq box36653_7_gram239_right_eq box36653_7_gram240_checked box36653_7_gram241_checked

def box36653_7_gram233 : Tree 11 := .split 0 0x0 0 5 (121628468289456) box36653_7_gram234 box36653_7_gram239
private theorem box36653_7_gram233_checked : box36653_7_gram233.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram229_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram233_run box36653_7_gram233_left_eq box36653_7_gram233_right_eq box36653_7_gram234_checked box36653_7_gram239_checked

def box36653_7_gram229 : Tree 11 := .split 1 0x53a8 0 8 (45600282120599) box36653_7_gram230 box36653_7_gram233
private theorem box36653_7_gram229_checked : box36653_7_gram229.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram228_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram229_run box36653_7_gram229_left_eq box36653_7_gram229_right_eq box36653_7_gram230_checked box36653_7_gram233_checked

private theorem box36653_7_gram244_run : box36653_7_gram228_right.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram228_right :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram228_right

private def box36653_7_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram228_right 0 0 0 8 (45600282120599) false).map Grid.toRows)
private def box36653_7_gram244_left : Option (Grid 11) := box36653_7_gram244_leftRows.map Grid.ofRows
private theorem box36653_7_gram244_left_eq : splitChild? row36653Orientation.signs box36653_7_gram228_right 0 0 0 8 (45600282120599) false = box36653_7_gram244_left := by decide +kernel

private def box36653_7_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram228_right 0 0 0 8 (45600282120599) true).map Grid.toRows)
private def box36653_7_gram244_right : Option (Grid 11) := box36653_7_gram244_rightRows.map Grid.ofRows
private theorem box36653_7_gram244_right_eq : splitChild? row36653Orientation.signs box36653_7_gram228_right 0 0 0 8 (45600282120599) true = box36653_7_gram244_right := by decide +kernel

private def box36653_7_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram244_left.bind (run row36653Orientation.signs 8 0x50645062605264806540652064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150))).map Grid.toRows)
private def box36653_7_gram245_run0 : Option (Grid 11) := box36653_7_gram245_run0Rows.map Grid.ofRows
private theorem box36653_7_gram245_run0_eq : (box36653_7_gram244_left.bind (run row36653Orientation.signs 8 0x50645062605264806540652064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150)) = box36653_7_gram245_run0 := by decide +kernel

private def box36653_7_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram245_run0.bind (run row36653Orientation.signs 8 0x50645062605264806540652064204286608454a1425140515480645065206085a154603240515480))).map Grid.toRows)
private def box36653_7_gram245_run8 : Option (Grid 11) := box36653_7_gram245_run8Rows.map Grid.ofRows
private theorem box36653_7_gram245_run8_eq : (box36653_7_gram245_run0.bind (run row36653Orientation.signs 8 0x50645062605264806540652064204286608454a1425140515480645065206085a154603240515480)) = box36653_7_gram245_run8 := by decide +kernel

private def box36653_7_gram245_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram245_run8.bind (run row36653Orientation.signs 8 0x50645062605264806540652064204286608454a142514051))).map Grid.toRows)
private def box36653_7_gram245_run16 : Option (Grid 11) := box36653_7_gram245_run16Rows.map Grid.ofRows
private theorem box36653_7_gram245_run16_eq : (box36653_7_gram245_run8.bind (run row36653Orientation.signs 8 0x50645062605264806540652064204286608454a142514051)) = box36653_7_gram245_run16 := by decide +kernel

private def box36653_7_gram245_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram245_run16.bind (run row36653Orientation.signs 4 0x5064506260526480))).map Grid.toRows)
private def box36653_7_gram245_run24 : Option (Grid 11) := box36653_7_gram245_run24Rows.map Grid.ofRows
private theorem box36653_7_gram245_run24_eq : (box36653_7_gram245_run16.bind (run row36653Orientation.signs 4 0x5064506260526480)) = box36653_7_gram245_run24 := by decide +kernel

private theorem box36653_7_gram245_run : box36653_7_gram244_left.bind (run row36653Orientation.signs 28 0x50645062605264806540652064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150) = box36653_7_gram245_run24 :=
  run_from_eq row36653Orientation.signs 8 20 0x50645062605264806540652064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150 box36653_7_gram245_run0_eq (run_from_eq row36653Orientation.signs 8 12 0x50645062605264806540652064204286608454a1425140515480645065206085a154603240515480 box36653_7_gram245_run8_eq (run_from_eq row36653Orientation.signs 8 4 0x50645062605264806540652064204286608454a142514051 box36653_7_gram245_run16_eq (box36653_7_gram245_run24_eq)))

def box36653_7_gram245 : Tree 11 := .close 28 0x50645062605264806540652064204286608454a1425140515480645065206085a15460324051548065203210608565824081318082508150
private theorem box36653_7_gram245_checked : box36653_7_gram245.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram244_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram245_run (by decide +kernel)

private def box36653_7_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram244_right.bind (run row36653Orientation.signs 7 0xa0525310a285a083318082508150))).map Grid.toRows)
private def box36653_7_gram246_run0 : Option (Grid 11) := box36653_7_gram246_run0Rows.map Grid.ofRows
private theorem box36653_7_gram246_run0_eq : (box36653_7_gram244_right.bind (run row36653Orientation.signs 7 0xa0525310a285a083318082508150)) = box36653_7_gram246_run0 := by decide +kernel

private theorem box36653_7_gram246_run : box36653_7_gram244_right.bind (run row36653Orientation.signs 7 0xa0525310a285a083318082508150) = box36653_7_gram246_run0 :=
  box36653_7_gram246_run0_eq

private def box36653_7_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram246_run0 0 0 5 8 (-20257553397647) false).map Grid.toRows)
private def box36653_7_gram246_left : Option (Grid 11) := box36653_7_gram246_leftRows.map Grid.ofRows
private theorem box36653_7_gram246_left_eq : splitChild? row36653Orientation.signs box36653_7_gram246_run0 0 0 5 8 (-20257553397647) false = box36653_7_gram246_left := by decide +kernel

private def box36653_7_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram246_run0 0 0 5 8 (-20257553397647) true).map Grid.toRows)
private def box36653_7_gram246_right : Option (Grid 11) := box36653_7_gram246_rightRows.map Grid.ofRows
private theorem box36653_7_gram246_right_eq : splitChild? row36653Orientation.signs box36653_7_gram246_run0 0 0 5 8 (-20257553397647) true = box36653_7_gram246_right := by decide +kernel

private def box36653_7_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram246_left.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380a3404251405154804380a08540515480))).map Grid.toRows)
private def box36653_7_gram247_run0 : Option (Grid 11) := box36653_7_gram247_run0Rows.map Grid.ofRows
private theorem box36653_7_gram247_run0_eq : (box36653_7_gram246_left.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380a3404251405154804380a08540515480)) = box36653_7_gram247_run0 := by decide +kernel

private def box36653_7_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram247_run0.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380))).map Grid.toRows)
private def box36653_7_gram247_run8 : Option (Grid 11) := box36653_7_gram247_run8Rows.map Grid.ofRows
private theorem box36653_7_gram247_run8_eq : (box36653_7_gram247_run0.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380)) = box36653_7_gram247_run8 := by decide +kernel

private def box36653_7_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram247_run8.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053))).map Grid.toRows)
private def box36653_7_gram247_run16 : Option (Grid 11) := box36653_7_gram247_run16Rows.map Grid.ofRows
private theorem box36653_7_gram247_run16_eq : (box36653_7_gram247_run8.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053)) = box36653_7_gram247_run16 := by decide +kernel

private def box36653_7_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram247_run16.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a4804380))).map Grid.toRows)
private def box36653_7_gram247_run24 : Option (Grid 11) := box36653_7_gram247_run24Rows.map Grid.ofRows
private theorem box36653_7_gram247_run24_eq : (box36653_7_gram247_run16.bind (run row36653Orientation.signs 8 0x20a4a25454634263653254a14251405154a0a4804380)) = box36653_7_gram247_run24 := by decide +kernel

private def box36653_7_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram247_run24.bind (run row36653Orientation.signs 3 0x20a4a2545463))).map Grid.toRows)
private def box36653_7_gram247_run32 : Option (Grid 11) := box36653_7_gram247_run32Rows.map Grid.ofRows
private theorem box36653_7_gram247_run32_eq : (box36653_7_gram247_run24.bind (run row36653Orientation.signs 3 0x20a4a2545463)) = box36653_7_gram247_run32 := by decide +kernel

private theorem box36653_7_gram247_run : box36653_7_gram246_left.bind (run row36653Orientation.signs 35 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380a3404251405154804380a08540515480) = box36653_7_gram247_run32 :=
  run_from_eq row36653Orientation.signs 8 27 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380a3404251405154804380a08540515480 box36653_7_gram247_run0_eq (run_from_eq row36653Orientation.signs 8 19 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380 box36653_7_gram247_run8_eq (run_from_eq row36653Orientation.signs 8 11 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053 box36653_7_gram247_run16_eq (run_from_eq row36653Orientation.signs 8 3 0x20a4a25454634263653254a14251405154a0a4804380 box36653_7_gram247_run24_eq (box36653_7_gram247_run32_eq))))

def box36653_7_gram247 : Tree 11 := .close 35 0x20a4a25454634263653254a14251405154a0a48043803250a1503240a1404286a08350838053405164a054a05380534053a8a0834380a3404251405154804380a08540515480
private theorem box36653_7_gram247_checked : box36653_7_gram247.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram246_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram247_run (by decide +kernel)

private def box36653_7_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram246_right.bind (run row36653Orientation.signs 8 0x504240515420426332404286438554a14251405164a054804380a154a08360324051548053a882a5a3854081538082508150))).map Grid.toRows)
private def box36653_7_gram248_run0 : Option (Grid 11) := box36653_7_gram248_run0Rows.map Grid.ofRows
private theorem box36653_7_gram248_run0_eq : (box36653_7_gram246_right.bind (run row36653Orientation.signs 8 0x504240515420426332404286438554a14251405164a054804380a154a08360324051548053a882a5a3854081538082508150)) = box36653_7_gram248_run0 := by decide +kernel

private def box36653_7_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram248_run0.bind (run row36653Orientation.signs 8 0x504240515420426332404286438554a14251405164a054804380a154a08360324051))).map Grid.toRows)
private def box36653_7_gram248_run8 : Option (Grid 11) := box36653_7_gram248_run8Rows.map Grid.ofRows
private theorem box36653_7_gram248_run8_eq : (box36653_7_gram248_run0.bind (run row36653Orientation.signs 8 0x504240515420426332404286438554a14251405164a054804380a154a08360324051)) = box36653_7_gram248_run8 := by decide +kernel

private def box36653_7_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram248_run8.bind (run row36653Orientation.signs 8 0x504240515420426332404286438554a14251))).map Grid.toRows)
private def box36653_7_gram248_run16 : Option (Grid 11) := box36653_7_gram248_run16Rows.map Grid.ofRows
private theorem box36653_7_gram248_run16_eq : (box36653_7_gram248_run8.bind (run row36653Orientation.signs 8 0x504240515420426332404286438554a14251)) = box36653_7_gram248_run16 := by decide +kernel

private def box36653_7_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram248_run16.bind (run row36653Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36653_7_gram248_run24 : Option (Grid 11) := box36653_7_gram248_run24Rows.map Grid.ofRows
private theorem box36653_7_gram248_run24_eq : (box36653_7_gram248_run16.bind (run row36653Orientation.signs 1 0x5042)) = box36653_7_gram248_run24 := by decide +kernel

private theorem box36653_7_gram248_run : box36653_7_gram246_right.bind (run row36653Orientation.signs 25 0x504240515420426332404286438554a14251405164a054804380a154a08360324051548053a882a5a3854081538082508150) = box36653_7_gram248_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x504240515420426332404286438554a14251405164a054804380a154a08360324051548053a882a5a3854081538082508150 box36653_7_gram248_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x504240515420426332404286438554a14251405164a054804380a154a08360324051 box36653_7_gram248_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x504240515420426332404286438554a14251 box36653_7_gram248_run16_eq (box36653_7_gram248_run24_eq)))

def box36653_7_gram248 : Tree 11 := .close 25 0x504240515420426332404286438554a14251405164a054804380a154a08360324051548053a882a5a3854081538082508150
private theorem box36653_7_gram248_checked : box36653_7_gram248.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram246_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram248_run (by decide +kernel)

def box36653_7_gram246 : Tree 11 := .split 7 0xa0525310a285a083318082508150 5 8 (-20257553397647) box36653_7_gram247 box36653_7_gram248
private theorem box36653_7_gram246_checked : box36653_7_gram246.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram244_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram246_run box36653_7_gram246_left_eq box36653_7_gram246_right_eq box36653_7_gram247_checked box36653_7_gram248_checked

def box36653_7_gram244 : Tree 11 := .split 0 0x0 0 8 (45600282120599) box36653_7_gram245 box36653_7_gram246
private theorem box36653_7_gram244_checked : box36653_7_gram244.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram228_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram244_run box36653_7_gram244_left_eq box36653_7_gram244_right_eq box36653_7_gram245_checked box36653_7_gram246_checked

def box36653_7_gram228 : Tree 11 := .split 1 0x2150 5 8 (-45600282120600) box36653_7_gram229 box36653_7_gram244
theorem box36653_7_gram228_checked : box36653_7_gram228.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram227_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram228_run box36653_7_gram228_left_eq box36653_7_gram228_right_eq box36653_7_gram229_checked box36653_7_gram244_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
