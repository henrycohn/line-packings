module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram472_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram500_run0 : Option (Grid 11) := box36647_15_gram500_run0Rows.map Grid.ofRows
private theorem box36647_15_gram500_run0_eq : (box36647_15_gram472_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram500_run0 := by decide +kernel

private theorem box36647_15_gram500_run : box36647_15_gram472_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram500_run0 :=
  box36647_15_gram500_run0_eq

private def box36647_15_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram500_run0 0 0 4 5 (16915968338578) false).map Grid.toRows)
private def box36647_15_gram500_left : Option (Grid 11) := box36647_15_gram500_leftRows.map Grid.ofRows
private theorem box36647_15_gram500_left_eq : splitChild? row36647Orientation.signs box36647_15_gram500_run0 0 0 4 5 (16915968338578) false = box36647_15_gram500_left := by decide +kernel

private def box36647_15_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram500_run0 0 0 4 5 (16915968338578) true).map Grid.toRows)
private def box36647_15_gram500_right : Option (Grid 11) := box36647_15_gram500_rightRows.map Grid.ofRows
private theorem box36647_15_gram500_right_eq : splitChild? row36647Orientation.signs box36647_15_gram500_run0 0 0 4 5 (16915968338578) true = box36647_15_gram500_right := by decide +kernel

private def box36647_15_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram500_left.bind (run row36647Orientation.signs 8 0x9154215443a8a4654265a05260525041))).map Grid.toRows)
private def box36647_15_gram501_run0 : Option (Grid 11) := box36647_15_gram501_run0Rows.map Grid.ofRows
private theorem box36647_15_gram501_run0_eq : (box36647_15_gram500_left.bind (run row36647Orientation.signs 8 0x9154215443a8a4654265a05260525041)) = box36647_15_gram501_run0 := by decide +kernel

private theorem box36647_15_gram501_run : box36647_15_gram500_left.bind (run row36647Orientation.signs 8 0x9154215443a8a4654265a05260525041) = box36647_15_gram501_run0 :=
  box36647_15_gram501_run0_eq

private def box36647_15_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram501_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram501_left : Option (Grid 11) := box36647_15_gram501_leftRows.map Grid.ofRows
private theorem box36647_15_gram501_left_eq : splitChild? row36647Orientation.signs box36647_15_gram501_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram501_left := by decide +kernel

private def box36647_15_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram501_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram501_right : Option (Grid 11) := box36647_15_gram501_rightRows.map Grid.ofRows
private theorem box36647_15_gram501_right_eq : splitChild? row36647Orientation.signs box36647_15_gram501_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram501_right := by decide +kernel

private def box36647_15_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram501_left.bind (run row36647Orientation.signs 2 0x86946194))).map Grid.toRows)
private def box36647_15_gram502_run0 : Option (Grid 11) := box36647_15_gram502_run0Rows.map Grid.ofRows
private theorem box36647_15_gram502_run0_eq : (box36647_15_gram501_left.bind (run row36647Orientation.signs 2 0x86946194)) = box36647_15_gram502_run0 := by decide +kernel

private theorem box36647_15_gram502_run : box36647_15_gram501_left.bind (run row36647Orientation.signs 2 0x86946194) = box36647_15_gram502_run0 :=
  box36647_15_gram502_run0_eq

private def box36647_15_gram502_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram502_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram502_left : Option (Grid 11) := box36647_15_gram502_leftRows.map Grid.ofRows
private theorem box36647_15_gram502_left_eq : splitChild? row36647Orientation.signs box36647_15_gram502_run0 0 0 5 6 (139702372770378) false = box36647_15_gram502_left := by decide +kernel

private def box36647_15_gram502_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram502_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram502_right : Option (Grid 11) := box36647_15_gram502_rightRows.map Grid.ofRows
private theorem box36647_15_gram502_right_eq : splitChild? row36647Orientation.signs box36647_15_gram502_run0 0 0 5 6 (139702372770378) true = box36647_15_gram502_right := by decide +kernel

private def box36647_15_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram502_left.bind (run row36647Orientation.signs 8 0x82a686a4a465a26542652165986495646152))).map Grid.toRows)
private def box36647_15_gram503_run0 : Option (Grid 11) := box36647_15_gram503_run0Rows.map Grid.ofRows
private theorem box36647_15_gram503_run0_eq : (box36647_15_gram502_left.bind (run row36647Orientation.signs 8 0x82a686a4a465a26542652165986495646152)) = box36647_15_gram503_run0 := by decide +kernel

private def box36647_15_gram503_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram503_run0.bind (run row36647Orientation.signs 1 0x82a6))).map Grid.toRows)
private def box36647_15_gram503_run8 : Option (Grid 11) := box36647_15_gram503_run8Rows.map Grid.ofRows
private theorem box36647_15_gram503_run8_eq : (box36647_15_gram503_run0.bind (run row36647Orientation.signs 1 0x82a6)) = box36647_15_gram503_run8 := by decide +kernel

private theorem box36647_15_gram503_run : box36647_15_gram502_left.bind (run row36647Orientation.signs 9 0x82a686a4a465a26542652165986495646152) = box36647_15_gram503_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x82a686a4a465a26542652165986495646152 box36647_15_gram503_run0_eq (box36647_15_gram503_run8_eq)

private def box36647_15_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram503_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram503_left : Option (Grid 11) := box36647_15_gram503_leftRows.map Grid.ofRows
private theorem box36647_15_gram503_left_eq : splitChild? row36647Orientation.signs box36647_15_gram503_run8 0 0 4 5 (10776648116988) false = box36647_15_gram503_left := by decide +kernel

private def box36647_15_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram503_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram503_right : Option (Grid 11) := box36647_15_gram503_rightRows.map Grid.ofRows
private theorem box36647_15_gram503_right_eq : splitChild? row36647Orientation.signs box36647_15_gram503_run8 0 0 4 5 (10776648116988) true = box36647_15_gram503_right := by decide +kernel

private def box36647_15_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram503_left.bind (run row36647Orientation.signs 8 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061904185a6a46585649154605240525041))).map Grid.toRows)
private def box36647_15_gram504_run0 : Option (Grid 11) := box36647_15_gram504_run0Rows.map Grid.ofRows
private theorem box36647_15_gram504_run0_eq : (box36647_15_gram503_left.bind (run row36647Orientation.signs 8 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061904185a6a46585649154605240525041)) = box36647_15_gram504_run0 := by decide +kernel

private def box36647_15_gram504_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram504_run0.bind (run row36647Orientation.signs 8 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061))).map Grid.toRows)
private def box36647_15_gram504_run8 : Option (Grid 11) := box36647_15_gram504_run8Rows.map Grid.ofRows
private theorem box36647_15_gram504_run8_eq : (box36647_15_gram504_run0.bind (run row36647Orientation.signs 8 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061)) = box36647_15_gram504_run8 := by decide +kernel

private def box36647_15_gram504_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram504_run8.bind (run row36647Orientation.signs 7 0xa05150415021402121a0a120a098))).map Grid.toRows)
private def box36647_15_gram504_run16 : Option (Grid 11) := box36647_15_gram504_run16Rows.map Grid.ofRows
private theorem box36647_15_gram504_run16_eq : (box36647_15_gram504_run8.bind (run row36647Orientation.signs 7 0xa05150415021402121a0a120a098)) = box36647_15_gram504_run16 := by decide +kernel

private theorem box36647_15_gram504_run : box36647_15_gram503_left.bind (run row36647Orientation.signs 23 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061904185a6a46585649154605240525041) = box36647_15_gram504_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061904185a6a46585649154605240525041 box36647_15_gram504_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061 box36647_15_gram504_run8_eq (box36647_15_gram504_run16_eq))

def box36647_15_gram504 : Tree 11 := .close 23 0xa05150415021402121a0a120a09890868065a96498548654a154a0615061904185a6a46585649154605240525041
private theorem box36647_15_gram504_checked : box36647_15_gram504.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram503_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram504_run (by decide +kernel)

private def box36647_15_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram503_right.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154506185a67495a4654265956460525041))).map Grid.toRows)
private def box36647_15_gram505_run0 : Option (Grid 11) := box36647_15_gram505_run0Rows.map Grid.ofRows
private theorem box36647_15_gram505_run0_eq : (box36647_15_gram503_right.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154506185a67495a4654265956460525041)) = box36647_15_gram505_run0 := by decide +kernel

private def box36647_15_gram505_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram505_run0.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154))).map Grid.toRows)
private def box36647_15_gram505_run8 : Option (Grid 11) := box36647_15_gram505_run8Rows.map Grid.ofRows
private theorem box36647_15_gram505_run8_eq : (box36647_15_gram505_run0.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154)) = box36647_15_gram505_run8 := by decide +kernel

private def box36647_15_gram505_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram505_run8.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a68065))).map Grid.toRows)
private def box36647_15_gram505_run16 : Option (Grid 11) := box36647_15_gram505_run16Rows.map Grid.ofRows
private theorem box36647_15_gram505_run16_eq : (box36647_15_gram505_run8.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a68065)) = box36647_15_gram505_run16 := by decide +kernel

private def box36647_15_gram505_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram505_run16.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a16580659854))).map Grid.toRows)
private def box36647_15_gram505_run24 : Option (Grid 11) := box36647_15_gram505_run24Rows.map Grid.ofRows
private theorem box36647_15_gram505_run24_eq : (box36647_15_gram505_run16.bind (run row36647Orientation.signs 8 0x98a2a9828230327443823270821082a981a6a16580659854)) = box36647_15_gram505_run24 := by decide +kernel

private def box36647_15_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram505_run24.bind (run row36647Orientation.signs 4 0x98a2a98282303274))).map Grid.toRows)
private def box36647_15_gram505_run32 : Option (Grid 11) := box36647_15_gram505_run32Rows.map Grid.ofRows
private theorem box36647_15_gram505_run32_eq : (box36647_15_gram505_run24.bind (run row36647Orientation.signs 4 0x98a2a98282303274)) = box36647_15_gram505_run32 := by decide +kernel

private theorem box36647_15_gram505_run : box36647_15_gram503_right.bind (run row36647Orientation.signs 36 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154506185a67495a4654265956460525041) = box36647_15_gram505_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154506185a67495a4654265956460525041 box36647_15_gram505_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154 box36647_15_gram505_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a68065 box36647_15_gram505_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x98a2a9828230327443823270821082a981a6a16580659854 box36647_15_gram505_run24_eq (box36647_15_gram505_run32_eq))))

def box36647_15_gram505 : Tree 11 := .close 36 0x98a2a9828230327443823270821082a981a6a165806598547254615470837492506185a692a6806586a481946194a984a964875492549154506185a67495a4654265956460525041
private theorem box36647_15_gram505_checked : box36647_15_gram505.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram503_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram505_run (by decide +kernel)

def box36647_15_gram503 : Tree 11 := .split 9 0x82a686a4a465a26542652165986495646152 4 5 (10776648116988) box36647_15_gram504 box36647_15_gram505
private theorem box36647_15_gram503_checked : box36647_15_gram503.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram502_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram503_run box36647_15_gram503_left_eq box36647_15_gram503_right_eq box36647_15_gram504_checked box36647_15_gram505_checked

private def box36647_15_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram502_right.bind (run row36647Orientation.signs 8 0x85a682a686a4a465a2654265216595645062))).map Grid.toRows)
private def box36647_15_gram506_run0 : Option (Grid 11) := box36647_15_gram506_run0Rows.map Grid.ofRows
private theorem box36647_15_gram506_run0_eq : (box36647_15_gram502_right.bind (run row36647Orientation.signs 8 0x85a682a686a4a465a2654265216595645062)) = box36647_15_gram506_run0 := by decide +kernel

private def box36647_15_gram506_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram506_run0.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_15_gram506_run8 : Option (Grid 11) := box36647_15_gram506_run8Rows.map Grid.ofRows
private theorem box36647_15_gram506_run8_eq : (box36647_15_gram506_run0.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_15_gram506_run8 := by decide +kernel

private theorem box36647_15_gram506_run : box36647_15_gram502_right.bind (run row36647Orientation.signs 9 0x85a682a686a4a465a2654265216595645062) = box36647_15_gram506_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x85a682a686a4a465a2654265216595645062 box36647_15_gram506_run0_eq (box36647_15_gram506_run8_eq)

private def box36647_15_gram506_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram506_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram506_left : Option (Grid 11) := box36647_15_gram506_leftRows.map Grid.ofRows
private theorem box36647_15_gram506_left_eq : splitChild? row36647Orientation.signs box36647_15_gram506_run8 0 0 4 5 (10776648116988) false = box36647_15_gram506_left := by decide +kernel

private def box36647_15_gram506_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram506_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram506_right : Option (Grid 11) := box36647_15_gram506_rightRows.map Grid.ofRows
private theorem box36647_15_gram506_right_eq : splitChild? row36647Orientation.signs box36647_15_gram506_run8 0 0 4 5 (10776648116988) true = box36647_15_gram506_right := by decide +kernel

private def box36647_15_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram506_left.bind (run row36647Orientation.signs 8 0x425121a0a09880969086a96498548654a061904185a6956486549154605240525041))).map Grid.toRows)
private def box36647_15_gram507_run0 : Option (Grid 11) := box36647_15_gram507_run0Rows.map Grid.ofRows
private theorem box36647_15_gram507_run0_eq : (box36647_15_gram506_left.bind (run row36647Orientation.signs 8 0x425121a0a09880969086a96498548654a061904185a6956486549154605240525041)) = box36647_15_gram507_run0 := by decide +kernel

private def box36647_15_gram507_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram507_run0.bind (run row36647Orientation.signs 8 0x425121a0a09880969086a96498548654a061))).map Grid.toRows)
private def box36647_15_gram507_run8 : Option (Grid 11) := box36647_15_gram507_run8Rows.map Grid.ofRows
private theorem box36647_15_gram507_run8_eq : (box36647_15_gram507_run0.bind (run row36647Orientation.signs 8 0x425121a0a09880969086a96498548654a061)) = box36647_15_gram507_run8 := by decide +kernel

private def box36647_15_gram507_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram507_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram507_run16 : Option (Grid 11) := box36647_15_gram507_run16Rows.map Grid.ofRows
private theorem box36647_15_gram507_run16_eq : (box36647_15_gram507_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram507_run16 := by decide +kernel

private theorem box36647_15_gram507_run : box36647_15_gram506_left.bind (run row36647Orientation.signs 17 0x425121a0a09880969086a96498548654a061904185a6956486549154605240525041) = box36647_15_gram507_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x425121a0a09880969086a96498548654a061904185a6956486549154605240525041 box36647_15_gram507_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x425121a0a09880969086a96498548654a061 box36647_15_gram507_run8_eq (box36647_15_gram507_run16_eq))

def box36647_15_gram507 : Tree 11 := .close 17 0x425121a0a09880969086a96498548654a061904185a6956486549154605240525041
private theorem box36647_15_gram507_checked : box36647_15_gram507.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram506_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram507_run (by decide +kernel)

private def box36647_15_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram506_right.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a481946194915461524052a465426580659564605242515041))).map Grid.toRows)
private def box36647_15_gram508_run0 : Option (Grid 11) := box36647_15_gram508_run0Rows.map Grid.ofRows
private theorem box36647_15_gram508_run0_eq : (box36647_15_gram506_right.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a481946194915461524052a465426580659564605242515041)) = box36647_15_gram508_run0 := by decide +kernel

private def box36647_15_gram508_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram508_run0.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a48194619491546152))).map Grid.toRows)
private def box36647_15_gram508_run8 : Option (Grid 11) := box36647_15_gram508_run8Rows.map Grid.ofRows
private theorem box36647_15_gram508_run8_eq : (box36647_15_gram508_run0.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a48194619491546152)) = box36647_15_gram508_run8 := by decide +kernel

private def box36647_15_gram508_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram508_run8.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152))).map Grid.toRows)
private def box36647_15_gram508_run16 : Option (Grid 11) := box36647_15_gram508_run16Rows.map Grid.ofRows
private theorem box36647_15_gram508_run16_eq : (box36647_15_gram508_run8.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152)) = box36647_15_gram508_run16 := by decide +kernel

private def box36647_15_gram508_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram508_run16.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a061))).map Grid.toRows)
private def box36647_15_gram508_run24 : Option (Grid 11) := box36647_15_gram508_run24Rows.map Grid.ofRows
private theorem box36647_15_gram508_run24_eq : (box36647_15_gram508_run16.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a061)) = box36647_15_gram508_run24 := by decide +kernel

private def box36647_15_gram508_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram508_run24.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a6))).map Grid.toRows)
private def box36647_15_gram508_run32 : Option (Grid 11) := box36647_15_gram508_run32Rows.map Grid.ofRows
private theorem box36647_15_gram508_run32_eq : (box36647_15_gram508_run24.bind (run row36647Orientation.signs 8 0xa210a098908686a5a964985485429041821040a885a6)) = box36647_15_gram508_run32 := by decide +kernel

private def box36647_15_gram508_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram508_run32.bind (run row36647Orientation.signs 3 0xa210a0989086))).map Grid.toRows)
private def box36647_15_gram508_run40 : Option (Grid 11) := box36647_15_gram508_run40Rows.map Grid.ofRows
private theorem box36647_15_gram508_run40_eq : (box36647_15_gram508_run32.bind (run row36647Orientation.signs 3 0xa210a0989086)) = box36647_15_gram508_run40 := by decide +kernel

private theorem box36647_15_gram508_run : box36647_15_gram506_right.bind (run row36647Orientation.signs 43 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a481946194915461524052a465426580659564605242515041) = box36647_15_gram508_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a481946194915461524052a465426580659564605242515041 box36647_15_gram508_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a48194619491546152 box36647_15_gram508_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152 box36647_15_gram508_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a061 box36647_15_gram508_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa210a098908686a5a964985485429041821040a885a6 box36647_15_gram508_run32_eq (box36647_15_gram508_run40_eq)))))

def box36647_15_gram508 : Tree 11 := .close 43 0xa210a098908686a5a964985485429041821040a885a681a686a5a1658065815461528542a0615061821081a6a1652165615480546152506185a6216586a481946194915461524052a465426580659564605242515041
private theorem box36647_15_gram508_checked : box36647_15_gram508.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram506_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram508_run (by decide +kernel)

def box36647_15_gram506 : Tree 11 := .split 9 0x85a682a686a4a465a2654265216595645062 4 5 (10776648116988) box36647_15_gram507 box36647_15_gram508
private theorem box36647_15_gram506_checked : box36647_15_gram506.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram502_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram506_run box36647_15_gram506_left_eq box36647_15_gram506_right_eq box36647_15_gram507_checked box36647_15_gram508_checked

def box36647_15_gram502 : Tree 11 := .split 2 0x86946194 5 6 (139702372770378) box36647_15_gram503 box36647_15_gram506
private theorem box36647_15_gram502_checked : box36647_15_gram502.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram501_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram502_run box36647_15_gram502_left_eq box36647_15_gram502_right_eq box36647_15_gram503_checked box36647_15_gram506_checked

private def box36647_15_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram501_right.bind (run row36647Orientation.signs 2 0x61526194))).map Grid.toRows)
private def box36647_15_gram509_run0 : Option (Grid 11) := box36647_15_gram509_run0Rows.map Grid.ofRows
private theorem box36647_15_gram509_run0_eq : (box36647_15_gram501_right.bind (run row36647Orientation.signs 2 0x61526194)) = box36647_15_gram509_run0 := by decide +kernel

private theorem box36647_15_gram509_run : box36647_15_gram501_right.bind (run row36647Orientation.signs 2 0x61526194) = box36647_15_gram509_run0 :=
  box36647_15_gram509_run0_eq

private def box36647_15_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram509_run0 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram509_left : Option (Grid 11) := box36647_15_gram509_leftRows.map Grid.ofRows
private theorem box36647_15_gram509_left_eq : splitChild? row36647Orientation.signs box36647_15_gram509_run0 0 0 5 6 (139702372770378) false = box36647_15_gram509_left := by decide +kernel

private def box36647_15_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram509_run0 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram509_right : Option (Grid 11) := box36647_15_gram509_rightRows.map Grid.ofRows
private theorem box36647_15_gram509_right_eq : splitChild? row36647Orientation.signs box36647_15_gram509_run0 0 0 5 6 (139702372770378) true = box36647_15_gram509_right := by decide +kernel

private def box36647_15_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram509_left.bind (run row36647Orientation.signs 8 0x86a44052a465a265426521658194956461525061))).map Grid.toRows)
private def box36647_15_gram510_run0 : Option (Grid 11) := box36647_15_gram510_run0Rows.map Grid.ofRows
private theorem box36647_15_gram510_run0_eq : (box36647_15_gram509_left.bind (run row36647Orientation.signs 8 0x86a44052a465a265426521658194956461525061)) = box36647_15_gram510_run0 := by decide +kernel

private def box36647_15_gram510_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram510_run0.bind (run row36647Orientation.signs 2 0x86a44052))).map Grid.toRows)
private def box36647_15_gram510_run8 : Option (Grid 11) := box36647_15_gram510_run8Rows.map Grid.ofRows
private theorem box36647_15_gram510_run8_eq : (box36647_15_gram510_run0.bind (run row36647Orientation.signs 2 0x86a44052)) = box36647_15_gram510_run8 := by decide +kernel

private theorem box36647_15_gram510_run : box36647_15_gram509_left.bind (run row36647Orientation.signs 10 0x86a44052a465a265426521658194956461525061) = box36647_15_gram510_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x86a44052a465a265426521658194956461525061 box36647_15_gram510_run0_eq (box36647_15_gram510_run8_eq)

private def box36647_15_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram510_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram510_left : Option (Grid 11) := box36647_15_gram510_leftRows.map Grid.ofRows
private theorem box36647_15_gram510_left_eq : splitChild? row36647Orientation.signs box36647_15_gram510_run8 0 0 4 5 (10776648116988) false = box36647_15_gram510_left := by decide +kernel

private def box36647_15_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram510_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram510_right : Option (Grid 11) := box36647_15_gram510_rightRows.map Grid.ofRows
private theorem box36647_15_gram510_right_eq : splitChild? row36647Orientation.signs box36647_15_gram510_run8 0 0 4 5 (10776648116988) true = box36647_15_gram510_right := by decide +kernel

private def box36647_15_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram510_left.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a06150619041a46542659154605240525041))).map Grid.toRows)
private def box36647_15_gram511_run0 : Option (Grid 11) := box36647_15_gram511_run0Rows.map Grid.ofRows
private theorem box36647_15_gram511_run0_eq : (box36647_15_gram510_left.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a06150619041a46542659154605240525041)) = box36647_15_gram511_run0 := by decide +kernel

private def box36647_15_gram511_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram511_run0.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a061))).map Grid.toRows)
private def box36647_15_gram511_run8 : Option (Grid 11) := box36647_15_gram511_run8Rows.map Grid.ofRows
private theorem box36647_15_gram511_run8_eq : (box36647_15_gram511_run0.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a061)) = box36647_15_gram511_run8 := by decide +kernel

private def box36647_15_gram511_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram511_run8.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a098))).map Grid.toRows)
private def box36647_15_gram511_run16 : Option (Grid 11) := box36647_15_gram511_run16Rows.map Grid.ofRows
private theorem box36647_15_gram511_run16_eq : (box36647_15_gram511_run8.bind (run row36647Orientation.signs 8 0xa0515041a0215021402121a0a120a098)) = box36647_15_gram511_run16 := by decide +kernel

private theorem box36647_15_gram511_run : box36647_15_gram510_left.bind (run row36647Orientation.signs 24 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a06150619041a46542659154605240525041) = box36647_15_gram511_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a06150619041a46542659154605240525041 box36647_15_gram511_run0_eq (run_from_eq row36647Orientation.signs 8 8 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a061 box36647_15_gram511_run8_eq (box36647_15_gram511_run16_eq))

def box36647_15_gram511 : Tree 11 := .close 24 0xa0515041a0215021402121a0a120a09880969086a9649864a15460525042a06150619041a46542659154605240525041
private theorem box36647_15_gram511_checked : box36647_15_gram511.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram510_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram511_run (by decide +kernel)

private def box36647_15_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram510_right.bind (run row36647Orientation.signs 8 0xa120a210a098a0849864a061806140619041a1652165a9648164915461544061619495649154))).map Grid.toRows)
private def box36647_15_gram512_run0 : Option (Grid 11) := box36647_15_gram512_run0Rows.map Grid.ofRows
private theorem box36647_15_gram512_run0_eq : (box36647_15_gram510_right.bind (run row36647Orientation.signs 8 0xa120a210a098a0849864a061806140619041a1652165a9648164915461544061619495649154)) = box36647_15_gram512_run0 := by decide +kernel

private def box36647_15_gram512_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram512_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a0849864a061806140619041a1652165))).map Grid.toRows)
private def box36647_15_gram512_run8 : Option (Grid 11) := box36647_15_gram512_run8Rows.map Grid.ofRows
private theorem box36647_15_gram512_run8_eq : (box36647_15_gram512_run0.bind (run row36647Orientation.signs 8 0xa120a210a098a0849864a061806140619041a1652165)) = box36647_15_gram512_run8 := by decide +kernel

private def box36647_15_gram512_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram512_run8.bind (run row36647Orientation.signs 3 0xa120a210a098))).map Grid.toRows)
private def box36647_15_gram512_run16 : Option (Grid 11) := box36647_15_gram512_run16Rows.map Grid.ofRows
private theorem box36647_15_gram512_run16_eq : (box36647_15_gram512_run8.bind (run row36647Orientation.signs 3 0xa120a210a098)) = box36647_15_gram512_run16 := by decide +kernel

private theorem box36647_15_gram512_run : box36647_15_gram510_right.bind (run row36647Orientation.signs 19 0xa120a210a098a0849864a061806140619041a1652165a9648164915461544061619495649154) = box36647_15_gram512_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0xa120a210a098a0849864a061806140619041a1652165a9648164915461544061619495649154 box36647_15_gram512_run0_eq (run_from_eq row36647Orientation.signs 8 3 0xa120a210a098a0849864a061806140619041a1652165 box36647_15_gram512_run8_eq (box36647_15_gram512_run16_eq))

def box36647_15_gram512 : Tree 11 := .close 19 0xa120a210a098a0849864a061806140619041a1652165a9648164915461544061619495649154
private theorem box36647_15_gram512_checked : box36647_15_gram512.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram510_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram512_run (by decide +kernel)

def box36647_15_gram510 : Tree 11 := .split 10 0x86a44052a465a265426521658194956461525061 4 5 (10776648116988) box36647_15_gram511 box36647_15_gram512
private theorem box36647_15_gram510_checked : box36647_15_gram510.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram509_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram510_run box36647_15_gram510_left_eq box36647_15_gram510_right_eq box36647_15_gram511_checked box36647_15_gram512_checked

private def box36647_15_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram509_right.bind (run row36647Orientation.signs 8 0x63849864904186a4a465a2654265216540659564))).map Grid.toRows)
private def box36647_15_gram513_run0 : Option (Grid 11) := box36647_15_gram513_run0Rows.map Grid.ofRows
private theorem box36647_15_gram513_run0_eq : (box36647_15_gram509_right.bind (run row36647Orientation.signs 8 0x63849864904186a4a465a2654265216540659564)) = box36647_15_gram513_run0 := by decide +kernel

private def box36647_15_gram513_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram513_run0.bind (run row36647Orientation.signs 2 0x63849864))).map Grid.toRows)
private def box36647_15_gram513_run8 : Option (Grid 11) := box36647_15_gram513_run8Rows.map Grid.ofRows
private theorem box36647_15_gram513_run8_eq : (box36647_15_gram513_run0.bind (run row36647Orientation.signs 2 0x63849864)) = box36647_15_gram513_run8 := by decide +kernel

private theorem box36647_15_gram513_run : box36647_15_gram509_right.bind (run row36647Orientation.signs 10 0x63849864904186a4a465a2654265216540659564) = box36647_15_gram513_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x63849864904186a4a465a2654265216540659564 box36647_15_gram513_run0_eq (box36647_15_gram513_run8_eq)

private def box36647_15_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram513_run8 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram513_left : Option (Grid 11) := box36647_15_gram513_leftRows.map Grid.ofRows
private theorem box36647_15_gram513_left_eq : splitChild? row36647Orientation.signs box36647_15_gram513_run8 0 0 4 5 (10776648116988) false = box36647_15_gram513_left := by decide +kernel

private def box36647_15_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram513_run8 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram513_right : Option (Grid 11) := box36647_15_gram513_rightRows.map Grid.ofRows
private theorem box36647_15_gram513_right_eq : splitChild? row36647Orientation.signs box36647_15_gram513_run8 0 0 4 5 (10776648116988) true = box36647_15_gram513_right := by decide +kernel

private def box36647_15_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram513_left.bind (run row36647Orientation.signs 8 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a154915490544052504250618096a465426595643154605240525041))).map Grid.toRows)
private def box36647_15_gram514_run0 : Option (Grid 11) := box36647_15_gram514_run0Rows.map Grid.ofRows
private theorem box36647_15_gram514_run0_eq : (box36647_15_gram513_left.bind (run row36647Orientation.signs 8 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a154915490544052504250618096a465426595643154605240525041)) = box36647_15_gram514_run0 := by decide +kernel

private def box36647_15_gram514_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram514_run0.bind (run row36647Orientation.signs 8 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a15491549054405250425061))).map Grid.toRows)
private def box36647_15_gram514_run8 : Option (Grid 11) := box36647_15_gram514_run8Rows.map Grid.ofRows
private theorem box36647_15_gram514_run8_eq : (box36647_15_gram514_run0.bind (run row36647Orientation.signs 8 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a15491549054405250425061)) = box36647_15_gram514_run8 := by decide +kernel

private def box36647_15_gram514_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram514_run8.bind (run row36647Orientation.signs 8 0x63a1a3816381a32121a0816031606320a0988096a06586a48194))).map Grid.toRows)
private def box36647_15_gram514_run16 : Option (Grid 11) := box36647_15_gram514_run16Rows.map Grid.ofRows
private theorem box36647_15_gram514_run16_eq : (box36647_15_gram514_run8.bind (run row36647Orientation.signs 8 0x63a1a3816381a32121a0816031606320a0988096a06586a48194)) = box36647_15_gram514_run16 := by decide +kernel

private def box36647_15_gram514_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram514_run16.bind (run row36647Orientation.signs 5 0x63a1a3816381a32121a0))).map Grid.toRows)
private def box36647_15_gram514_run24 : Option (Grid 11) := box36647_15_gram514_run24Rows.map Grid.ofRows
private theorem box36647_15_gram514_run24_eq : (box36647_15_gram514_run16.bind (run row36647Orientation.signs 5 0x63a1a3816381a32121a0)) = box36647_15_gram514_run24 := by decide +kernel

private theorem box36647_15_gram514_run : box36647_15_gram513_left.bind (run row36647Orientation.signs 29 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a154915490544052504250618096a465426595643154605240525041) = box36647_15_gram514_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a154915490544052504250618096a465426595643154605240525041 box36647_15_gram514_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a15491549054405250425061 box36647_15_gram514_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x63a1a3816381a32121a0816031606320a0988096a06586a48194 box36647_15_gram514_run16_eq (box36647_15_gram514_run24_eq)))

def box36647_15_gram514 : Tree 11 := .close 29 0x63a1a3816381a32121a0816031606320a0988096a06586a48194a084a964a154915490544052504250618096a465426595643154605240525041
private theorem box36647_15_gram514_checked : box36647_15_gram514.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram513_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram514_run (by decide +kernel)

private def box36647_15_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram513_right.bind (run row36647Orientation.signs 8 0xa120a098a165a0849864a0618061406190418610809621658194a964916481646154615290412165619491546052405242515041))).map Grid.toRows)
private def box36647_15_gram515_run0 : Option (Grid 11) := box36647_15_gram515_run0Rows.map Grid.ofRows
private theorem box36647_15_gram515_run0_eq : (box36647_15_gram513_right.bind (run row36647Orientation.signs 8 0xa120a098a165a0849864a0618061406190418610809621658194a964916481646154615290412165619491546052405242515041)) = box36647_15_gram515_run0 := by decide +kernel

private def box36647_15_gram515_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram515_run0.bind (run row36647Orientation.signs 8 0xa120a098a165a0849864a0618061406190418610809621658194a9649164816461546152))).map Grid.toRows)
private def box36647_15_gram515_run8 : Option (Grid 11) := box36647_15_gram515_run8Rows.map Grid.ofRows
private theorem box36647_15_gram515_run8_eq : (box36647_15_gram515_run0.bind (run row36647Orientation.signs 8 0xa120a098a165a0849864a0618061406190418610809621658194a9649164816461546152)) = box36647_15_gram515_run8 := by decide +kernel

private def box36647_15_gram515_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram515_run8.bind (run row36647Orientation.signs 8 0xa120a098a165a0849864a0618061406190418610))).map Grid.toRows)
private def box36647_15_gram515_run16 : Option (Grid 11) := box36647_15_gram515_run16Rows.map Grid.ofRows
private theorem box36647_15_gram515_run16_eq : (box36647_15_gram515_run8.bind (run row36647Orientation.signs 8 0xa120a098a165a0849864a0618061406190418610)) = box36647_15_gram515_run16 := by decide +kernel

private def box36647_15_gram515_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram515_run16.bind (run row36647Orientation.signs 2 0xa120a098))).map Grid.toRows)
private def box36647_15_gram515_run24 : Option (Grid 11) := box36647_15_gram515_run24Rows.map Grid.ofRows
private theorem box36647_15_gram515_run24_eq : (box36647_15_gram515_run16.bind (run row36647Orientation.signs 2 0xa120a098)) = box36647_15_gram515_run24 := by decide +kernel

private theorem box36647_15_gram515_run : box36647_15_gram513_right.bind (run row36647Orientation.signs 26 0xa120a098a165a0849864a0618061406190418610809621658194a964916481646154615290412165619491546052405242515041) = box36647_15_gram515_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa120a098a165a0849864a0618061406190418610809621658194a964916481646154615290412165619491546052405242515041 box36647_15_gram515_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa120a098a165a0849864a0618061406190418610809621658194a9649164816461546152 box36647_15_gram515_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa120a098a165a0849864a0618061406190418610 box36647_15_gram515_run16_eq (box36647_15_gram515_run24_eq)))

def box36647_15_gram515 : Tree 11 := .close 26 0xa120a098a165a0849864a0618061406190418610809621658194a964916481646154615290412165619491546052405242515041
private theorem box36647_15_gram515_checked : box36647_15_gram515.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram513_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram515_run (by decide +kernel)

def box36647_15_gram513 : Tree 11 := .split 10 0x63849864904186a4a465a2654265216540659564 4 5 (10776648116988) box36647_15_gram514 box36647_15_gram515
private theorem box36647_15_gram513_checked : box36647_15_gram513.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram509_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram513_run box36647_15_gram513_left_eq box36647_15_gram513_right_eq box36647_15_gram514_checked box36647_15_gram515_checked

def box36647_15_gram509 : Tree 11 := .split 2 0x61526194 5 6 (139702372770378) box36647_15_gram510 box36647_15_gram513
private theorem box36647_15_gram509_checked : box36647_15_gram509.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram501_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram509_run box36647_15_gram509_left_eq box36647_15_gram509_right_eq box36647_15_gram510_checked box36647_15_gram513_checked

def box36647_15_gram501 : Tree 11 := .split 8 0x9154215443a8a4654265a05260525041 4 6 (-164259653656738) box36647_15_gram502 box36647_15_gram509
private theorem box36647_15_gram501_checked : box36647_15_gram501.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram500_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram501_run box36647_15_gram501_left_eq box36647_15_gram501_right_eq box36647_15_gram502_checked box36647_15_gram509_checked

private def box36647_15_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram500_right.bind (run row36647Orientation.signs 8 0x42512165a0626152605221a66194915495646452425121a66194915443a8a46542659564))).map Grid.toRows)
private def box36647_15_gram516_run0 : Option (Grid 11) := box36647_15_gram516_run0Rows.map Grid.ofRows
private theorem box36647_15_gram516_run0_eq : (box36647_15_gram500_right.bind (run row36647Orientation.signs 8 0x42512165a0626152605221a66194915495646452425121a66194915443a8a46542659564)) = box36647_15_gram516_run0 := by decide +kernel

private def box36647_15_gram516_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram516_run0.bind (run row36647Orientation.signs 8 0x42512165a0626152605221a66194915495646452))).map Grid.toRows)
private def box36647_15_gram516_run8 : Option (Grid 11) := box36647_15_gram516_run8Rows.map Grid.ofRows
private theorem box36647_15_gram516_run8_eq : (box36647_15_gram516_run0.bind (run row36647Orientation.signs 8 0x42512165a0626152605221a66194915495646452)) = box36647_15_gram516_run8 := by decide +kernel

private def box36647_15_gram516_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram516_run8.bind (run row36647Orientation.signs 2 0x42512165))).map Grid.toRows)
private def box36647_15_gram516_run16 : Option (Grid 11) := box36647_15_gram516_run16Rows.map Grid.ofRows
private theorem box36647_15_gram516_run16_eq : (box36647_15_gram516_run8.bind (run row36647Orientation.signs 2 0x42512165)) = box36647_15_gram516_run16 := by decide +kernel

private theorem box36647_15_gram516_run : box36647_15_gram500_right.bind (run row36647Orientation.signs 18 0x42512165a0626152605221a66194915495646452425121a66194915443a8a46542659564) = box36647_15_gram516_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x42512165a0626152605221a66194915495646452425121a66194915443a8a46542659564 box36647_15_gram516_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x42512165a0626152605221a66194915495646452 box36647_15_gram516_run8_eq (box36647_15_gram516_run16_eq))

private def box36647_15_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram516_run16 0 0 5 6 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram516_left : Option (Grid 11) := box36647_15_gram516_leftRows.map Grid.ofRows
private theorem box36647_15_gram516_left_eq : splitChild? row36647Orientation.signs box36647_15_gram516_run16 0 0 5 6 (139702372770378) false = box36647_15_gram516_left := by decide +kernel

private def box36647_15_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram516_run16 0 0 5 6 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram516_right : Option (Grid 11) := box36647_15_gram516_rightRows.map Grid.ofRows
private theorem box36647_15_gram516_right_eq : splitChild? row36647Orientation.signs box36647_15_gram516_run16 0 0 5 6 (139702372770378) true = box36647_15_gram516_right := by decide +kernel

private def box36647_15_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram516_left.bind (run row36647Orientation.signs 8 0x615250212154216561949154a26542659564))).map Grid.toRows)
private def box36647_15_gram517_run0 : Option (Grid 11) := box36647_15_gram517_run0Rows.map Grid.ofRows
private theorem box36647_15_gram517_run0_eq : (box36647_15_gram516_left.bind (run row36647Orientation.signs 8 0x615250212154216561949154a26542659564)) = box36647_15_gram517_run0 := by decide +kernel

private def box36647_15_gram517_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram517_run0.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_15_gram517_run8 : Option (Grid 11) := box36647_15_gram517_run8Rows.map Grid.ofRows
private theorem box36647_15_gram517_run8_eq : (box36647_15_gram517_run0.bind (run row36647Orientation.signs 1 0x6152)) = box36647_15_gram517_run8 := by decide +kernel

private theorem box36647_15_gram517_run : box36647_15_gram516_left.bind (run row36647Orientation.signs 9 0x615250212154216561949154a26542659564) = box36647_15_gram517_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615250212154216561949154a26542659564 box36647_15_gram517_run0_eq (box36647_15_gram517_run8_eq)

private def box36647_15_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram517_run8 0 0 4 6 (-165307570216622) false).map Grid.toRows)
private def box36647_15_gram517_left : Option (Grid 11) := box36647_15_gram517_leftRows.map Grid.ofRows
private theorem box36647_15_gram517_left_eq : splitChild? row36647Orientation.signs box36647_15_gram517_run8 0 0 4 6 (-165307570216622) false = box36647_15_gram517_left := by decide +kernel

private def box36647_15_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram517_run8 0 0 4 6 (-165307570216622) true).map Grid.toRows)
private def box36647_15_gram517_right : Option (Grid 11) := box36647_15_gram517_rightRows.map Grid.ofRows
private theorem box36647_15_gram517_right_eq : splitChild? row36647Orientation.signs box36647_15_gram517_run8 0 0 4 6 (-165307570216622) true = box36647_15_gram517_right := by decide +kernel

private def box36647_15_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram517_left.bind (run row36647Orientation.signs 8 0x8061506185a682a681a686a4a96460525061804181a67495a465a16586948194986495649164615460524051))).map Grid.toRows)
private def box36647_15_gram518_run0 : Option (Grid 11) := box36647_15_gram518_run0Rows.map Grid.ofRows
private theorem box36647_15_gram518_run0_eq : (box36647_15_gram517_left.bind (run row36647Orientation.signs 8 0x8061506185a682a681a686a4a96460525061804181a67495a465a16586948194986495649164615460524051)) = box36647_15_gram518_run0 := by decide +kernel

private def box36647_15_gram518_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram518_run0.bind (run row36647Orientation.signs 8 0x8061506185a682a681a686a4a96460525061804181a67495a465a165))).map Grid.toRows)
private def box36647_15_gram518_run8 : Option (Grid 11) := box36647_15_gram518_run8Rows.map Grid.ofRows
private theorem box36647_15_gram518_run8_eq : (box36647_15_gram518_run0.bind (run row36647Orientation.signs 8 0x8061506185a682a681a686a4a96460525061804181a67495a465a165)) = box36647_15_gram518_run8 := by decide +kernel

private def box36647_15_gram518_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram518_run8.bind (run row36647Orientation.signs 6 0x8061506185a682a681a686a4))).map Grid.toRows)
private def box36647_15_gram518_run16 : Option (Grid 11) := box36647_15_gram518_run16Rows.map Grid.ofRows
private theorem box36647_15_gram518_run16_eq : (box36647_15_gram518_run8.bind (run row36647Orientation.signs 6 0x8061506185a682a681a686a4)) = box36647_15_gram518_run16 := by decide +kernel

private theorem box36647_15_gram518_run : box36647_15_gram517_left.bind (run row36647Orientation.signs 22 0x8061506185a682a681a686a4a96460525061804181a67495a465a16586948194986495649164615460524051) = box36647_15_gram518_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x8061506185a682a681a686a4a96460525061804181a67495a465a16586948194986495649164615460524051 box36647_15_gram518_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x8061506185a682a681a686a4a96460525061804181a67495a465a165 box36647_15_gram518_run8_eq (box36647_15_gram518_run16_eq))

private def box36647_15_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram518_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram518_left : Option (Grid 11) := box36647_15_gram518_leftRows.map Grid.ofRows
private theorem box36647_15_gram518_left_eq : splitChild? row36647Orientation.signs box36647_15_gram518_run16 0 0 4 5 (23055288560168) false = box36647_15_gram518_left := by decide +kernel

private def box36647_15_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram518_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram518_right : Option (Grid 11) := box36647_15_gram518_rightRows.map Grid.ofRows
private theorem box36647_15_gram518_right_eq : splitChild? row36647Orientation.signs box36647_15_gram518_run16 0 0 4 5 (23055288560168) true = box36647_15_gram518_right := by decide +kernel

private def box36647_15_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram518_left.bind (run row36647Orientation.signs 8 0xa98282303274a964985492547254438285423270821082a97495a465426595649854925481548054708387428542425140518210))).map Grid.toRows)
private def box36647_15_gram519_run0 : Option (Grid 11) := box36647_15_gram519_run0Rows.map Grid.ofRows
private theorem box36647_15_gram519_run0_eq : (box36647_15_gram518_left.bind (run row36647Orientation.signs 8 0xa98282303274a964985492547254438285423270821082a97495a465426595649854925481548054708387428542425140518210)) = box36647_15_gram519_run0 := by decide +kernel

private def box36647_15_gram519_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram519_run0.bind (run row36647Orientation.signs 8 0xa98282303274a964985492547254438285423270821082a97495a4654265956498549254))).map Grid.toRows)
private def box36647_15_gram519_run8 : Option (Grid 11) := box36647_15_gram519_run8Rows.map Grid.ofRows
private theorem box36647_15_gram519_run8_eq : (box36647_15_gram519_run0.bind (run row36647Orientation.signs 8 0xa98282303274a964985492547254438285423270821082a97495a4654265956498549254)) = box36647_15_gram519_run8 := by decide +kernel

private def box36647_15_gram519_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram519_run8.bind (run row36647Orientation.signs 8 0xa98282303274a964985492547254438285423270))).map Grid.toRows)
private def box36647_15_gram519_run16 : Option (Grid 11) := box36647_15_gram519_run16Rows.map Grid.ofRows
private theorem box36647_15_gram519_run16_eq : (box36647_15_gram519_run8.bind (run row36647Orientation.signs 8 0xa98282303274a964985492547254438285423270)) = box36647_15_gram519_run16 := by decide +kernel

private def box36647_15_gram519_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram519_run16.bind (run row36647Orientation.signs 2 0xa9828230))).map Grid.toRows)
private def box36647_15_gram519_run24 : Option (Grid 11) := box36647_15_gram519_run24Rows.map Grid.ofRows
private theorem box36647_15_gram519_run24_eq : (box36647_15_gram519_run16.bind (run row36647Orientation.signs 2 0xa9828230)) = box36647_15_gram519_run24 := by decide +kernel

private theorem box36647_15_gram519_run : box36647_15_gram518_left.bind (run row36647Orientation.signs 26 0xa98282303274a964985492547254438285423270821082a97495a465426595649854925481548054708387428542425140518210) = box36647_15_gram519_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0xa98282303274a964985492547254438285423270821082a97495a465426595649854925481548054708387428542425140518210 box36647_15_gram519_run0_eq (run_from_eq row36647Orientation.signs 8 10 0xa98282303274a964985492547254438285423270821082a97495a4654265956498549254 box36647_15_gram519_run8_eq (run_from_eq row36647Orientation.signs 8 2 0xa98282303274a964985492547254438285423270 box36647_15_gram519_run16_eq (box36647_15_gram519_run24_eq)))

def box36647_15_gram519 : Tree 11 := .close 26 0xa98282303274a964985492547254438285423270821082a97495a465426595649854925481548054708387428542425140518210
private theorem box36647_15_gram519_checked : box36647_15_gram519.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram518_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram519_run (by decide +kernel)

private def box36647_15_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram518_right.bind (run row36647Orientation.signs 8 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164985492547083a4526452874242518210))).map Grid.toRows)
private def box36647_15_gram520_run0 : Option (Grid 11) := box36647_15_gram520_run0Rows.map Grid.ofRows
private theorem box36647_15_gram520_run0_eq : (box36647_15_gram518_right.bind (run row36647Orientation.signs 8 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164985492547083a4526452874242518210)) = box36647_15_gram520_run0 := by decide +kernel

private def box36647_15_gram520_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram520_run0.bind (run row36647Orientation.signs 8 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164))).map Grid.toRows)
private def box36647_15_gram520_run8 : Option (Grid 11) := box36647_15_gram520_run8Rows.map Grid.ofRows
private theorem box36647_15_gram520_run8_eq : (box36647_15_gram520_run0.bind (run row36647Orientation.signs 8 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164)) = box36647_15_gram520_run8 := by decide +kernel

private def box36647_15_gram520_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram520_run8.bind (run row36647Orientation.signs 8 0xa482823082a9327492547254749243823270))).map Grid.toRows)
private def box36647_15_gram520_run16 : Option (Grid 11) := box36647_15_gram520_run16Rows.map Grid.ofRows
private theorem box36647_15_gram520_run16_eq : (box36647_15_gram520_run8.bind (run row36647Orientation.signs 8 0xa482823082a9327492547254749243823270)) = box36647_15_gram520_run16 := by decide +kernel

private def box36647_15_gram520_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram520_run16.bind (run row36647Orientation.signs 1 0xa482))).map Grid.toRows)
private def box36647_15_gram520_run24 : Option (Grid 11) := box36647_15_gram520_run24Rows.map Grid.ofRows
private theorem box36647_15_gram520_run24_eq : (box36647_15_gram520_run16.bind (run row36647Orientation.signs 1 0xa482)) = box36647_15_gram520_run24 := by decide +kernel

private theorem box36647_15_gram520_run : box36647_15_gram518_right.bind (run row36647Orientation.signs 25 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164985492547083a4526452874242518210) = box36647_15_gram520_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164985492547083a4526452874242518210 box36647_15_gram520_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164 box36647_15_gram520_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa482823082a9327492547254749243823270 box36647_15_gram520_run16_eq (box36647_15_gram520_run24_eq)))

def box36647_15_gram520 : Tree 11 := .close 25 0xa482823082a9327492547254749243823270821082a9749542658194a96495649164985492547083a4526452874242518210
private theorem box36647_15_gram520_checked : box36647_15_gram520.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram518_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram520_run (by decide +kernel)

def box36647_15_gram518 : Tree 11 := .split 22 0x8061506185a682a681a686a4a96460525061804181a67495a465a16586948194986495649164615460524051 4 5 (23055288560168) box36647_15_gram519 box36647_15_gram520
private theorem box36647_15_gram518_checked : box36647_15_gram518.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram517_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram518_run box36647_15_gram518_left_eq box36647_15_gram518_right_eq box36647_15_gram519_checked box36647_15_gram520_checked

private def box36647_15_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram517_right.bind (run row36647Orientation.signs 8 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165406586a4819498649164615460525061))).map Grid.toRows)
private def box36647_15_gram521_run0 : Option (Grid 11) := box36647_15_gram521_run0Rows.map Grid.ofRows
private theorem box36647_15_gram521_run0_eq : (box36647_15_gram517_right.bind (run row36647Orientation.signs 8 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165406586a4819498649164615460525061)) = box36647_15_gram521_run0 := by decide +kernel

private def box36647_15_gram521_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram521_run0.bind (run row36647Orientation.signs 8 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165))).map Grid.toRows)
private def box36647_15_gram521_run8 : Option (Grid 11) := box36647_15_gram521_run8Rows.map Grid.ofRows
private theorem box36647_15_gram521_run8_eq : (box36647_15_gram521_run0.bind (run row36647Orientation.signs 8 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165)) = box36647_15_gram521_run8 := by decide +kernel

private def box36647_15_gram521_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram521_run8.bind (run row36647Orientation.signs 8 0xa120a098a084a9649864a061806140619041))).map Grid.toRows)
private def box36647_15_gram521_run16 : Option (Grid 11) := box36647_15_gram521_run16Rows.map Grid.ofRows
private theorem box36647_15_gram521_run16_eq : (box36647_15_gram521_run8.bind (run row36647Orientation.signs 8 0xa120a098a084a9649864a061806140619041)) = box36647_15_gram521_run16 := by decide +kernel

private def box36647_15_gram521_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram521_run16.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_15_gram521_run24 : Option (Grid 11) := box36647_15_gram521_run24Rows.map Grid.ofRows
private theorem box36647_15_gram521_run24_eq : (box36647_15_gram521_run16.bind (run row36647Orientation.signs 1 0xa120)) = box36647_15_gram521_run24 := by decide +kernel

private theorem box36647_15_gram521_run : box36647_15_gram517_right.bind (run row36647Orientation.signs 25 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165406586a4819498649164615460525061) = box36647_15_gram521_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165406586a4819498649164615460525061 box36647_15_gram521_run0_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165 box36647_15_gram521_run8_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a098a084a9649864a061806140619041 box36647_15_gram521_run16_eq (box36647_15_gram521_run24_eq)))

def box36647_15_gram521 : Tree 11 := .close 25 0xa120a098a084a9649864a061806140619041a4658164645286a140214265a1652165406586a4819498649164615460525061
private theorem box36647_15_gram521_checked : box36647_15_gram521.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram517_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram521_run (by decide +kernel)

def box36647_15_gram517 : Tree 11 := .split 9 0x615250212154216561949154a26542659564 4 6 (-165307570216622) box36647_15_gram518 box36647_15_gram521
private theorem box36647_15_gram517_checked : box36647_15_gram517.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram516_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram517_run box36647_15_gram517_left_eq box36647_15_gram517_right_eq box36647_15_gram518_checked box36647_15_gram521_checked

private def box36647_15_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram516_right.bind (run row36647Orientation.signs 7 0x915495646452615282a6a2654265))).map Grid.toRows)
private def box36647_15_gram522_run0 : Option (Grid 11) := box36647_15_gram522_run0Rows.map Grid.ofRows
private theorem box36647_15_gram522_run0_eq : (box36647_15_gram516_right.bind (run row36647Orientation.signs 7 0x915495646452615282a6a2654265)) = box36647_15_gram522_run0 := by decide +kernel

private theorem box36647_15_gram522_run : box36647_15_gram516_right.bind (run row36647Orientation.signs 7 0x915495646452615282a6a2654265) = box36647_15_gram522_run0 :=
  box36647_15_gram522_run0_eq

private def box36647_15_gram522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram522_run0 0 0 4 6 (-165936395281593) false).map Grid.toRows)
private def box36647_15_gram522_left : Option (Grid 11) := box36647_15_gram522_leftRows.map Grid.ofRows
private theorem box36647_15_gram522_left_eq : splitChild? row36647Orientation.signs box36647_15_gram522_run0 0 0 4 6 (-165936395281593) false = box36647_15_gram522_left := by decide +kernel

private def box36647_15_gram522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram522_run0 0 0 4 6 (-165936395281593) true).map Grid.toRows)
private def box36647_15_gram522_right : Option (Grid 11) := box36647_15_gram522_rightRows.map Grid.ofRows
private theorem box36647_15_gram522_right_eq : splitChild? row36647Orientation.signs box36647_15_gram522_run0 0 0 4 6 (-165936395281593) true = box36647_15_gram522_right := by decide +kernel

private def box36647_15_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram522_left.bind (run row36647Orientation.signs 8 0x4051a061506160525061a1658065615260525061502185a682a686a461542154a46521658694619498649564))).map Grid.toRows)
private def box36647_15_gram523_run0 : Option (Grid 11) := box36647_15_gram523_run0Rows.map Grid.ofRows
private theorem box36647_15_gram523_run0_eq : (box36647_15_gram522_left.bind (run row36647Orientation.signs 8 0x4051a061506160525061a1658065615260525061502185a682a686a461542154a46521658694619498649564)) = box36647_15_gram523_run0 := by decide +kernel

private def box36647_15_gram523_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram523_run0.bind (run row36647Orientation.signs 8 0x4051a061506160525061a1658065615260525061502185a682a686a4))).map Grid.toRows)
private def box36647_15_gram523_run8 : Option (Grid 11) := box36647_15_gram523_run8Rows.map Grid.ofRows
private theorem box36647_15_gram523_run8_eq : (box36647_15_gram523_run0.bind (run row36647Orientation.signs 8 0x4051a061506160525061a1658065615260525061502185a682a686a4)) = box36647_15_gram523_run8 := by decide +kernel

private def box36647_15_gram523_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram523_run8.bind (run row36647Orientation.signs 6 0x4051a061506160525061a165))).map Grid.toRows)
private def box36647_15_gram523_run16 : Option (Grid 11) := box36647_15_gram523_run16Rows.map Grid.ofRows
private theorem box36647_15_gram523_run16_eq : (box36647_15_gram523_run8.bind (run row36647Orientation.signs 6 0x4051a061506160525061a165)) = box36647_15_gram523_run16 := by decide +kernel

private theorem box36647_15_gram523_run : box36647_15_gram522_left.bind (run row36647Orientation.signs 22 0x4051a061506160525061a1658065615260525061502185a682a686a461542154a46521658694619498649564) = box36647_15_gram523_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x4051a061506160525061a1658065615260525061502185a682a686a461542154a46521658694619498649564 box36647_15_gram523_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x4051a061506160525061a1658065615260525061502185a682a686a4 box36647_15_gram523_run8_eq (box36647_15_gram523_run16_eq))

private def box36647_15_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram523_run16 0 0 4 5 (23055288560168) false).map Grid.toRows)
private def box36647_15_gram523_left : Option (Grid 11) := box36647_15_gram523_leftRows.map Grid.ofRows
private theorem box36647_15_gram523_left_eq : splitChild? row36647Orientation.signs box36647_15_gram523_run16 0 0 4 5 (23055288560168) false = box36647_15_gram523_left := by decide +kernel

private def box36647_15_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram523_run16 0 0 4 5 (23055288560168) true).map Grid.toRows)
private def box36647_15_gram523_right : Option (Grid 11) := box36647_15_gram523_rightRows.map Grid.ofRows
private theorem box36647_15_gram523_right_eq : splitChild? row36647Orientation.signs box36647_15_gram523_run16 0 0 4 5 (23055288560168) true = box36647_15_gram523_right := by decide +kernel

private def box36647_15_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram523_left.bind (run row36647Orientation.signs 8 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a881a6a465426581546154805442514051))).map Grid.toRows)
private def box36647_15_gram524_run0 : Option (Grid 11) := box36647_15_gram524_run0Rows.map Grid.ofRows
private theorem box36647_15_gram524_run0_eq : (box36647_15_gram523_left.bind (run row36647Orientation.signs 8 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a881a6a465426581546154805442514051)) = box36647_15_gram524_run0 := by decide +kernel

private def box36647_15_gram524_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram524_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a8))).map Grid.toRows)
private def box36647_15_gram524_run8 : Option (Grid 11) := box36647_15_gram524_run8Rows.map Grid.ofRows
private theorem box36647_15_gram524_run8_eq : (box36647_15_gram524_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a8)) = box36647_15_gram524_run8 := by decide +kernel

private def box36647_15_gram524_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram524_run8.bind (run row36647Orientation.signs 8 0x52a6a28686a585428610821085a681a6))).map Grid.toRows)
private def box36647_15_gram524_run16 : Option (Grid 11) := box36647_15_gram524_run16Rows.map Grid.ofRows
private theorem box36647_15_gram524_run16_eq : (box36647_15_gram524_run8.bind (run row36647Orientation.signs 8 0x52a6a28686a585428610821085a681a6)) = box36647_15_gram524_run16 := by decide +kernel

private theorem box36647_15_gram524_run : box36647_15_gram523_left.bind (run row36647Orientation.signs 24 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a881a6a465426581546154805442514051) = box36647_15_gram524_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a881a6a465426581546154805442514051 box36647_15_gram524_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a8 box36647_15_gram524_run8_eq (box36647_15_gram524_run16_eq))

def box36647_15_gram524 : Tree 11 := .close 24 0x52a6a28686a585428610821085a681a6a16586a48154805485425061821040a881a6a465426581546154805442514051
private theorem box36647_15_gram524_checked : box36647_15_gram524.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram523_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram524_run (by decide +kernel)

private def box36647_15_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram523_right.bind (run row36647Orientation.signs 8 0x419090a840a898548054a961a0615061904140a885a6a165806586a4a96491546154a4524251))).map Grid.toRows)
private def box36647_15_gram525_run0 : Option (Grid 11) := box36647_15_gram525_run0Rows.map Grid.ofRows
private theorem box36647_15_gram525_run0_eq : (box36647_15_gram523_right.bind (run row36647Orientation.signs 8 0x419090a840a898548054a961a0615061904140a885a6a165806586a4a96491546154a4524251)) = box36647_15_gram525_run0 := by decide +kernel

private def box36647_15_gram525_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram525_run0.bind (run row36647Orientation.signs 8 0x419090a840a898548054a961a0615061904140a885a6))).map Grid.toRows)
private def box36647_15_gram525_run8 : Option (Grid 11) := box36647_15_gram525_run8Rows.map Grid.ofRows
private theorem box36647_15_gram525_run8_eq : (box36647_15_gram525_run0.bind (run row36647Orientation.signs 8 0x419090a840a898548054a961a0615061904140a885a6)) = box36647_15_gram525_run8 := by decide +kernel

private def box36647_15_gram525_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram525_run8.bind (run row36647Orientation.signs 3 0x419090a840a8))).map Grid.toRows)
private def box36647_15_gram525_run16 : Option (Grid 11) := box36647_15_gram525_run16Rows.map Grid.ofRows
private theorem box36647_15_gram525_run16_eq : (box36647_15_gram525_run8.bind (run row36647Orientation.signs 3 0x419090a840a8)) = box36647_15_gram525_run16 := by decide +kernel

private theorem box36647_15_gram525_run : box36647_15_gram523_right.bind (run row36647Orientation.signs 19 0x419090a840a898548054a961a0615061904140a885a6a165806586a4a96491546154a4524251) = box36647_15_gram525_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x419090a840a898548054a961a0615061904140a885a6a165806586a4a96491546154a4524251 box36647_15_gram525_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x419090a840a898548054a961a0615061904140a885a6 box36647_15_gram525_run8_eq (box36647_15_gram525_run16_eq))

def box36647_15_gram525 : Tree 11 := .close 19 0x419090a840a898548054a961a0615061904140a885a6a165806586a4a96491546154a4524251
private theorem box36647_15_gram525_checked : box36647_15_gram525.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram523_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram525_run (by decide +kernel)

def box36647_15_gram523 : Tree 11 := .split 22 0x4051a061506160525061a1658065615260525061502185a682a686a461542154a46521658694619498649564 4 5 (23055288560168) box36647_15_gram524 box36647_15_gram525
private theorem box36647_15_gram523_checked : box36647_15_gram523.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram522_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram523_run box36647_15_gram523_left_eq box36647_15_gram523_right_eq box36647_15_gram524_checked box36647_15_gram525_checked

private def box36647_15_gram526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram522_right.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a4654265216581946194a964986495649164))).map Grid.toRows)
private def box36647_15_gram526_run0 : Option (Grid 11) := box36647_15_gram526_run0Rows.map Grid.ofRows
private theorem box36647_15_gram526_run0_eq : (box36647_15_gram522_right.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a4654265216581946194a964986495649164)) = box36647_15_gram526_run0 := by decide +kernel

private def box36647_15_gram526_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram526_run0.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a465))).map Grid.toRows)
private def box36647_15_gram526_run8 : Option (Grid 11) := box36647_15_gram526_run8Rows.map Grid.ofRows
private theorem box36647_15_gram526_run8_eq : (box36647_15_gram526_run0.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a465)) = box36647_15_gram526_run8 := by decide +kernel

private def box36647_15_gram526_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram526_run8.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a4916492549154))).map Grid.toRows)
private def box36647_15_gram526_run16 : Option (Grid 11) := box36647_15_gram526_run16Rows.map Grid.ofRows
private theorem box36647_15_gram526_run16_eq : (box36647_15_gram526_run8.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a4916492549154)) = box36647_15_gram526_run16 := by decide +kernel

private def box36647_15_gram526_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram526_run16.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a06180619041))).map Grid.toRows)
private def box36647_15_gram526_run24 : Option (Grid 11) := box36647_15_gram526_run24Rows.map Grid.ofRows
private theorem box36647_15_gram526_run24_eq : (box36647_15_gram526_run16.bind (run row36647Orientation.signs 8 0x84a2a4828290821082a981a980a990a89864a961a06180619041)) = box36647_15_gram526_run24 := by decide +kernel

private def box36647_15_gram526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram526_run24.bind (run row36647Orientation.signs 5 0x84a2a4828290821082a9))).map Grid.toRows)
private def box36647_15_gram526_run32 : Option (Grid 11) := box36647_15_gram526_run32Rows.map Grid.ofRows
private theorem box36647_15_gram526_run32_eq : (box36647_15_gram526_run24.bind (run row36647Orientation.signs 5 0x84a2a4828290821082a9)) = box36647_15_gram526_run32 := by decide +kernel

private theorem box36647_15_gram526_run : box36647_15_gram522_right.bind (run row36647Orientation.signs 37 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a4654265216581946194a964986495649164) = box36647_15_gram526_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a4654265216581946194a964986495649164 box36647_15_gram526_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a465 box36647_15_gram526_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a4916492549154 box36647_15_gram526_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x84a2a4828290821082a981a980a990a89864a961a06180619041 box36647_15_gram526_run24_eq (box36647_15_gram526_run32_eq))))

def box36647_15_gram526 : Tree 11 := .close 37 0x84a2a4828290821082a981a980a990a89864a961a061806190418041402181a9a16586a49164925491546154215464526152605240525061a4654265216581946194a964986495649164
private theorem box36647_15_gram526_checked : box36647_15_gram526.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram522_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram526_run (by decide +kernel)

def box36647_15_gram522 : Tree 11 := .split 7 0x915495646452615282a6a2654265 4 6 (-165936395281593) box36647_15_gram523 box36647_15_gram526
private theorem box36647_15_gram522_checked : box36647_15_gram522.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram516_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram522_run box36647_15_gram522_left_eq box36647_15_gram522_right_eq box36647_15_gram523_checked box36647_15_gram526_checked

def box36647_15_gram516 : Tree 11 := .split 18 0x42512165a0626152605221a66194915495646452425121a66194915443a8a46542659564 5 6 (139702372770378) box36647_15_gram517 box36647_15_gram522
private theorem box36647_15_gram516_checked : box36647_15_gram516.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram500_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram516_run box36647_15_gram516_left_eq box36647_15_gram516_right_eq box36647_15_gram517_checked box36647_15_gram522_checked

def box36647_15_gram500 : Tree 11 := .split 1 0xa265 4 5 (16915968338578) box36647_15_gram501 box36647_15_gram516
theorem box36647_15_gram500_checked : box36647_15_gram500.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram472_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram500_run box36647_15_gram500_left_eq box36647_15_gram500_right_eq box36647_15_gram501_checked box36647_15_gram516_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
