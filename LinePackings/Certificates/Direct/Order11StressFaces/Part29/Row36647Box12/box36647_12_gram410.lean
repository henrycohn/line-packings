module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram384_right.bind (run row36647Orientation.signs 3 0x85a69276a265))).map Grid.toRows)
private def box36647_12_gram410_run0 : Option (Grid 11) := box36647_12_gram410_run0Rows.map Grid.ofRows
private theorem box36647_12_gram410_run0_eq : (box36647_12_gram384_right.bind (run row36647Orientation.signs 3 0x85a69276a265)) = box36647_12_gram410_run0 := by decide +kernel

private theorem box36647_12_gram410_run : box36647_12_gram384_right.bind (run row36647Orientation.signs 3 0x85a69276a265) = box36647_12_gram410_run0 :=
  box36647_12_gram410_run0_eq

private def box36647_12_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram410_run0 0 0 4 5 (63107408756382) false).map Grid.toRows)
private def box36647_12_gram410_left : Option (Grid 11) := box36647_12_gram410_leftRows.map Grid.ofRows
private theorem box36647_12_gram410_left_eq : splitChild? row36647Orientation.signs box36647_12_gram410_run0 0 0 4 5 (63107408756382) false = box36647_12_gram410_left := by decide +kernel

private def box36647_12_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram410_run0 0 0 4 5 (63107408756382) true).map Grid.toRows)
private def box36647_12_gram410_right : Option (Grid 11) := box36647_12_gram410_rightRows.map Grid.ofRows
private theorem box36647_12_gram410_right_eq : splitChild? row36647Orientation.signs box36647_12_gram410_run0 0 0 4 5 (63107408756382) true = box36647_12_gram410_right := by decide +kernel

private def box36647_12_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram410_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_12_gram411_run0 : Option (Grid 11) := box36647_12_gram411_run0Rows.map Grid.ofRows
private theorem box36647_12_gram411_run0_eq : (box36647_12_gram410_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_12_gram411_run0 := by decide +kernel

private theorem box36647_12_gram411_run : box36647_12_gram410_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_12_gram411_run0 :=
  box36647_12_gram411_run0_eq

private def box36647_12_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram411_run0 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram411_left : Option (Grid 11) := box36647_12_gram411_leftRows.map Grid.ofRows
private theorem box36647_12_gram411_left_eq : splitChild? row36647Orientation.signs box36647_12_gram411_run0 0 0 4 6 (-187378836967209) false = box36647_12_gram411_left := by decide +kernel

private def box36647_12_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram411_run0 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram411_right : Option (Grid 11) := box36647_12_gram411_rightRows.map Grid.ofRows
private theorem box36647_12_gram411_right_eq : splitChild? row36647Orientation.signs box36647_12_gram411_run0 0 0 4 6 (-187378836967209) true = box36647_12_gram411_right := by decide +kernel

private def box36647_12_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram411_left.bind (run row36647Orientation.signs 8 0x42969254a06260525061425181a921a94296615292a1a96121a96194a9649864915482a6a496a465956486546154))).map Grid.toRows)
private def box36647_12_gram412_run0 : Option (Grid 11) := box36647_12_gram412_run0Rows.map Grid.ofRows
private theorem box36647_12_gram412_run0_eq : (box36647_12_gram411_left.bind (run row36647Orientation.signs 8 0x42969254a06260525061425181a921a94296615292a1a96121a96194a9649864915482a6a496a465956486546154)) = box36647_12_gram412_run0 := by decide +kernel

private def box36647_12_gram412_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram412_run0.bind (run row36647Orientation.signs 8 0x42969254a06260525061425181a921a94296615292a1a96121a96194a964))).map Grid.toRows)
private def box36647_12_gram412_run8 : Option (Grid 11) := box36647_12_gram412_run8Rows.map Grid.ofRows
private theorem box36647_12_gram412_run8_eq : (box36647_12_gram412_run0.bind (run row36647Orientation.signs 8 0x42969254a06260525061425181a921a94296615292a1a96121a96194a964)) = box36647_12_gram412_run8 := by decide +kernel

private def box36647_12_gram412_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram412_run8.bind (run row36647Orientation.signs 7 0x42969254a06260525061425181a9))).map Grid.toRows)
private def box36647_12_gram412_run16 : Option (Grid 11) := box36647_12_gram412_run16Rows.map Grid.ofRows
private theorem box36647_12_gram412_run16_eq : (box36647_12_gram412_run8.bind (run row36647Orientation.signs 7 0x42969254a06260525061425181a9)) = box36647_12_gram412_run16 := by decide +kernel

private theorem box36647_12_gram412_run : box36647_12_gram411_left.bind (run row36647Orientation.signs 23 0x42969254a06260525061425181a921a94296615292a1a96121a96194a9649864915482a6a496a465956486546154) = box36647_12_gram412_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x42969254a06260525061425181a921a94296615292a1a96121a96194a9649864915482a6a496a465956486546154 box36647_12_gram412_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x42969254a06260525061425181a921a94296615292a1a96121a96194a964 box36647_12_gram412_run8_eq (box36647_12_gram412_run16_eq))

private def box36647_12_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram412_run16 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram412_left : Option (Grid 11) := box36647_12_gram412_leftRows.map Grid.ofRows
private theorem box36647_12_gram412_left_eq : splitChild? row36647Orientation.signs box36647_12_gram412_run16 0 0 5 6 (137670265682877) false = box36647_12_gram412_left := by decide +kernel

private def box36647_12_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram412_run16 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram412_right : Option (Grid 11) := box36647_12_gram412_rightRows.map Grid.ofRows
private theorem box36647_12_gram412_right_eq : splitChild? row36647Orientation.signs box36647_12_gram412_run16 0 0 5 6 (137670265682877) true = box36647_12_gram412_right := by decide +kernel

private def box36647_12_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram412_left.bind (run row36647Orientation.signs 7 0xa96131206152215442a6a465a265))).map Grid.toRows)
private def box36647_12_gram413_run0 : Option (Grid 11) := box36647_12_gram413_run0Rows.map Grid.ofRows
private theorem box36647_12_gram413_run0_eq : (box36647_12_gram412_left.bind (run row36647Orientation.signs 7 0xa96131206152215442a6a465a265)) = box36647_12_gram413_run0 := by decide +kernel

private theorem box36647_12_gram413_run : box36647_12_gram412_left.bind (run row36647Orientation.signs 7 0xa96131206152215442a6a465a265) = box36647_12_gram413_run0 :=
  box36647_12_gram413_run0_eq

private def box36647_12_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram413_run0 0 0 4 5 (56893837345841) false).map Grid.toRows)
private def box36647_12_gram413_left : Option (Grid 11) := box36647_12_gram413_leftRows.map Grid.ofRows
private theorem box36647_12_gram413_left_eq : splitChild? row36647Orientation.signs box36647_12_gram413_run0 0 0 4 5 (56893837345841) false = box36647_12_gram413_left := by decide +kernel

private def box36647_12_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram413_run0 0 0 4 5 (56893837345841) true).map Grid.toRows)
private def box36647_12_gram413_right : Option (Grid 11) := box36647_12_gram413_rightRows.map Grid.ofRows
private theorem box36647_12_gram413_right_eq : splitChild? row36647Orientation.signs box36647_12_gram413_run0 0 0 4 5 (56893837345841) true = box36647_12_gram413_right := by decide +kernel

private def box36647_12_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram413_left.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265a1652165956463548254915461544251))).map Grid.toRows)
private def box36647_12_gram414_run0 : Option (Grid 11) := box36647_12_gram414_run0Rows.map Grid.ofRows
private theorem box36647_12_gram414_run0_eq : (box36647_12_gram413_left.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265a1652165956463548254915461544251)) = box36647_12_gram414_run0 := by decide +kernel

private def box36647_12_gram414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram414_run0.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265))).map Grid.toRows)
private def box36647_12_gram414_run8 : Option (Grid 11) := box36647_12_gram414_run8Rows.map Grid.ofRows
private theorem box36647_12_gram414_run8_eq : (box36647_12_gram414_run0.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265)) = box36647_12_gram414_run8 := by decide +kernel

private def box36647_12_gram414_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram414_run8.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154))).map Grid.toRows)
private def box36647_12_gram414_run16 : Option (Grid 11) := box36647_12_gram414_run16Rows.map Grid.ofRows
private theorem box36647_12_gram414_run16_eq : (box36647_12_gram414_run8.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154)) = box36647_12_gram414_run16 := by decide +kernel

private def box36647_12_gram414_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram414_run16.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342))).map Grid.toRows)
private def box36647_12_gram414_run24 : Option (Grid 11) := box36647_12_gram414_run24Rows.map Grid.ofRows
private theorem box36647_12_gram414_run24_eq : (box36647_12_gram414_run16.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342)) = box36647_12_gram414_run24 := by decide +kernel

private def box36647_12_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram414_run24.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a9))).map Grid.toRows)
private def box36647_12_gram414_run32 : Option (Grid 11) := box36647_12_gram414_run32Rows.map Grid.ofRows
private theorem box36647_12_gram414_run32_eq : (box36647_12_gram414_run24.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a9)) = box36647_12_gram414_run32 := by decide +kernel

private def box36647_12_gram414_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram414_run32.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a8539740853184))).map Grid.toRows)
private def box36647_12_gram414_run40 : Option (Grid 11) := box36647_12_gram414_run40Rows.map Grid.ofRows
private theorem box36647_12_gram414_run40_eq : (box36647_12_gram414_run32.bind (run row36647Orientation.signs 8 0x40a8a0654053504350626052534260a15041321043a8539740853184)) = box36647_12_gram414_run40 := by decide +kernel

private def box36647_12_gram414_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram414_run40.bind (run row36647Orientation.signs 6 0x40a8a0654053504350626052))).map Grid.toRows)
private def box36647_12_gram414_run48 : Option (Grid 11) := box36647_12_gram414_run48Rows.map Grid.ofRows
private theorem box36647_12_gram414_run48_eq : (box36647_12_gram414_run40.bind (run row36647Orientation.signs 6 0x40a8a0654053504350626052)) = box36647_12_gram414_run48 := by decide +kernel

private theorem box36647_12_gram414_run : box36647_12_gram413_left.bind (run row36647Orientation.signs 54 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265a1652165956463548254915461544251) = box36647_12_gram414_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265a1652165956463548254915461544251 box36647_12_gram414_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265 box36647_12_gram414_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154 box36647_12_gram414_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342 box36647_12_gram414_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a9 box36647_12_gram414_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a0654053504350626052534260a15041321043a8539740853184 box36647_12_gram414_run40_eq (box36647_12_gram414_run48_eq))))))

def box36647_12_gram414 : Tree 11 := .close 54 0x40a8a0654053504350626052534260a15041321043a85397408531848154a083a342408150618041321085a993a843a831849854815443826052a342a9615061405185a982a943a898549154a4526052a961a361502185a9a4654265a1652165956463548254915461544251
private theorem box36647_12_gram414_checked : box36647_12_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram413_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram414_run (by decide +kernel)

private def box36647_12_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram413_right.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a4654265a165216595646354915461544251))).map Grid.toRows)
private def box36647_12_gram415_run0 : Option (Grid 11) := box36647_12_gram415_run0Rows.map Grid.ofRows
private theorem box36647_12_gram415_run0_eq : (box36647_12_gram413_right.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a4654265a165216595646354915461544251)) = box36647_12_gram415_run0 := by decide +kernel

private def box36647_12_gram415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram415_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a465))).map Grid.toRows)
private def box36647_12_gram415_run8 : Option (Grid 11) := box36647_12_gram415_run8Rows.map Grid.ofRows
private theorem box36647_12_gram415_run8_eq : (box36647_12_gram415_run0.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a465)) = box36647_12_gram415_run8 := by decide +kernel

private def box36647_12_gram415_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram415_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a8429698549254))).map Grid.toRows)
private def box36647_12_gram415_run16 : Option (Grid 11) := box36647_12_gram415_run16Rows.map Grid.ofRows
private theorem box36647_12_gram415_run16_eq : (box36647_12_gram415_run8.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a8429698549254)) = box36647_12_gram415_run16 := by decide +kernel

private def box36647_12_gram415_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram415_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a342))).map Grid.toRows)
private def box36647_12_gram415_run24 : Option (Grid 11) := box36647_12_gram415_run24Rows.map Grid.ofRows
private theorem box36647_12_gram415_run24_eq : (box36647_12_gram415_run16.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a342)) = box36647_12_gram415_run24 := by decide +kernel

private def box36647_12_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram415_run24.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a0613210))).map Grid.toRows)
private def box36647_12_gram415_run32 : Option (Grid 11) := box36647_12_gram415_run32Rows.map Grid.ofRows
private theorem box36647_12_gram415_run32_eq : (box36647_12_gram415_run24.bind (run row36647Orientation.signs 8 0x21a0a120a2102154a083a342a0613210)) = box36647_12_gram415_run32 := by decide +kernel

private theorem box36647_12_gram415_run : box36647_12_gram413_right.bind (run row36647Orientation.signs 40 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a4654265a165216595646354915461544251) = box36647_12_gram415_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a4654265a165216595646354915461544251 box36647_12_gram415_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a465 box36647_12_gram415_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a8429698549254 box36647_12_gram415_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a342 box36647_12_gram415_run24_eq (box36647_12_gram415_run32_eq))))

def box36647_12_gram415 : Tree 11 := .close 40 0x21a0a120a2102154a083a342a061321043a8429692767685318481546052a34292a1804185a981a943a84296985492549154a961a36150614051502185a9a4654265a165216595646354915461544251
private theorem box36647_12_gram415_checked : box36647_12_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram413_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram415_run (by decide +kernel)

def box36647_12_gram413 : Tree 11 := .split 7 0xa96131206152215442a6a465a265 4 5 (56893837345841) box36647_12_gram414 box36647_12_gram415
private theorem box36647_12_gram413_checked : box36647_12_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram412_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram413_run box36647_12_gram413_left_eq box36647_12_gram413_right_eq box36647_12_gram414_checked box36647_12_gram415_checked

private def box36647_12_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram412_right.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a6749642967465a265956486549254215450627652))).map Grid.toRows)
private def box36647_12_gram416_run0 : Option (Grid 11) := box36647_12_gram416_run0Rows.map Grid.ofRows
private theorem box36647_12_gram416_run0_eq : (box36647_12_gram412_right.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a6749642967465a265956486549254215450627652)) = box36647_12_gram416_run0 := by decide +kernel

private def box36647_12_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run0.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a674964296))).map Grid.toRows)
private def box36647_12_gram416_run8 : Option (Grid 11) := box36647_12_gram416_run8Rows.map Grid.ofRows
private theorem box36647_12_gram416_run8_eq : (box36647_12_gram416_run0.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a674964296)) = box36647_12_gram416_run8 := by decide +kernel

private def box36647_12_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run8.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a94296927676949854))).map Grid.toRows)
private def box36647_12_gram416_run16 : Option (Grid 11) := box36647_12_gram416_run16Rows.map Grid.ofRows
private theorem box36647_12_gram416_run16_eq : (box36647_12_gram416_run8.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a94296927676949854)) = box36647_12_gram416_run16 := by decide +kernel

private def box36647_12_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run16.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1))).map Grid.toRows)
private def box36647_12_gram416_run24 : Option (Grid 11) := box36647_12_gram416_run24Rows.map Grid.ofRows
private theorem box36647_12_gram416_run24_eq : (box36647_12_gram416_run16.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1)) = box36647_12_gram416_run24 := by decide +kernel

private def box36647_12_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run24.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a9614051804150213120))).map Grid.toRows)
private def box36647_12_gram416_run32 : Option (Grid 11) := box36647_12_gram416_run32Rows.map Grid.ofRows
private theorem box36647_12_gram416_run32_eq : (box36647_12_gram416_run24.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a9614051804150213120)) = box36647_12_gram416_run32 := by decide +kernel

private def box36647_12_gram416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run32.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054))).map Grid.toRows)
private def box36647_12_gram416_run40 : Option (Grid 11) := box36647_12_gram416_run40Rows.map Grid.ofRows
private theorem box36647_12_gram416_run40_eq : (box36647_12_gram416_run32.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054)) = box36647_12_gram416_run40 := by decide +kernel

private def box36647_12_gram416_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run40.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a9))).map Grid.toRows)
private def box36647_12_gram416_run48 : Option (Grid 11) := box36647_12_gram416_run48Rows.map Grid.ofRows
private theorem box36647_12_gram416_run48_eq : (box36647_12_gram416_run40.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a9)) = box36647_12_gram416_run48 := by decide +kernel

private def box36647_12_gram416_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run48.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254))).map Grid.toRows)
private def box36647_12_gram416_run56 : Option (Grid 11) := box36647_12_gram416_run56Rows.map Grid.ofRows
private theorem box36647_12_gram416_run56_eq : (box36647_12_gram416_run48.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254)) = box36647_12_gram416_run56 := by decide +kernel

private def box36647_12_gram416_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run56.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452))).map Grid.toRows)
private def box36647_12_gram416_run64 : Option (Grid 11) := box36647_12_gram416_run64Rows.map Grid.ofRows
private theorem box36647_12_gram416_run64_eq : (box36647_12_gram416_run56.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452)) = box36647_12_gram416_run64 := by decide +kernel

private def box36647_12_gram416_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run64.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a84296))).map Grid.toRows)
private def box36647_12_gram416_run72 : Option (Grid 11) := box36647_12_gram416_run72Rows.map Grid.ofRows
private theorem box36647_12_gram416_run72_eq : (box36647_12_gram416_run64.bind (run row36647Orientation.signs 8 0xa652a251a120a2102154a083a342a021321043a84296)) = box36647_12_gram416_run72 := by decide +kernel

private def box36647_12_gram416_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram416_run72.bind (run row36647Orientation.signs 3 0xa652a251a120))).map Grid.toRows)
private def box36647_12_gram416_run80 : Option (Grid 11) := box36647_12_gram416_run80Rows.map Grid.ofRows
private theorem box36647_12_gram416_run80_eq : (box36647_12_gram416_run72.bind (run row36647Orientation.signs 3 0xa652a251a120)) = box36647_12_gram416_run80 := by decide +kernel

private theorem box36647_12_gram416_run : box36647_12_gram412_right.bind (run row36647Orientation.signs 83 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a6749642967465a265956486549254215450627652) = box36647_12_gram416_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a6749642967465a265956486549254215450627652 box36647_12_gram416_run0_eq (run_from_eq row36647Orientation.signs 8 67 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a674964296 box36647_12_gram416_run8_eq (run_from_eq row36647Orientation.signs 8 59 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a94296927676949854 box36647_12_gram416_run16_eq (run_from_eq row36647Orientation.signs 8 51 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1 box36647_12_gram416_run24_eq (run_from_eq row36647Orientation.signs 8 43 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a9614051804150213120 box36647_12_gram416_run32_eq (run_from_eq row36647Orientation.signs 8 35 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054 box36647_12_gram416_run40_eq (run_from_eq row36647Orientation.signs 8 27 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a9 box36647_12_gram416_run48_eq (run_from_eq row36647Orientation.signs 8 19 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254 box36647_12_gram416_run56_eq (run_from_eq row36647Orientation.signs 8 11 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452 box36647_12_gram416_run64_eq (run_from_eq row36647Orientation.signs 8 3 0xa652a251a120a2102154a083a342a021321043a84296 box36647_12_gram416_run72_eq (box36647_12_gram416_run80_eq))))))))))

def box36647_12_gram416 : Tree 11 := .close 83 0xa652a251a120a2102154a083a342a021321043a842969276769431849254815421548054a452a342408185a974964296769498549254a39293829562a452a9613270821085a982a97496429698549254915481548054706261526052a961405180415021312085a942968154215443729562615292a1a9615061405185a942969276769498549254915421546152a96185a6749642967465a265956486549254215450627652
private theorem box36647_12_gram416_checked : box36647_12_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram412_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram416_run (by decide +kernel)

def box36647_12_gram412 : Tree 11 := .split 23 0x42969254a06260525061425181a921a94296615292a1a96121a96194a9649864915482a6a496a465956486546154 5 6 (137670265682877) box36647_12_gram413 box36647_12_gram416
private theorem box36647_12_gram412_checked : box36647_12_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram411_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram412_run box36647_12_gram412_left_eq box36647_12_gram412_right_eq box36647_12_gram413_checked box36647_12_gram416_checked

private def box36647_12_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram411_right.bind (run row36647Orientation.signs 8 0xa0524251502181a92154a961425121a94265a964925491546152425142a621a6a465619498649564))).map Grid.toRows)
private def box36647_12_gram417_run0 : Option (Grid 11) := box36647_12_gram417_run0Rows.map Grid.ofRows
private theorem box36647_12_gram417_run0_eq : (box36647_12_gram411_right.bind (run row36647Orientation.signs 8 0xa0524251502181a92154a961425121a94265a964925491546152425142a621a6a465619498649564)) = box36647_12_gram417_run0 := by decide +kernel

private def box36647_12_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram417_run0.bind (run row36647Orientation.signs 8 0xa0524251502181a92154a961425121a94265a96492549154))).map Grid.toRows)
private def box36647_12_gram417_run8 : Option (Grid 11) := box36647_12_gram417_run8Rows.map Grid.ofRows
private theorem box36647_12_gram417_run8_eq : (box36647_12_gram417_run0.bind (run row36647Orientation.signs 8 0xa0524251502181a92154a961425121a94265a96492549154)) = box36647_12_gram417_run8 := by decide +kernel

private def box36647_12_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram417_run8.bind (run row36647Orientation.signs 4 0xa0524251502181a9))).map Grid.toRows)
private def box36647_12_gram417_run16 : Option (Grid 11) := box36647_12_gram417_run16Rows.map Grid.ofRows
private theorem box36647_12_gram417_run16_eq : (box36647_12_gram417_run8.bind (run row36647Orientation.signs 4 0xa0524251502181a9)) = box36647_12_gram417_run16 := by decide +kernel

private theorem box36647_12_gram417_run : box36647_12_gram411_right.bind (run row36647Orientation.signs 20 0xa0524251502181a92154a961425121a94265a964925491546152425142a621a6a465619498649564) = box36647_12_gram417_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0xa0524251502181a92154a961425121a94265a964925491546152425142a621a6a465619498649564 box36647_12_gram417_run0_eq (run_from_eq row36647Orientation.signs 8 4 0xa0524251502181a92154a961425121a94265a96492549154 box36647_12_gram417_run8_eq (box36647_12_gram417_run16_eq))

private def box36647_12_gram417_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram417_run16 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram417_left : Option (Grid 11) := box36647_12_gram417_leftRows.map Grid.ofRows
private theorem box36647_12_gram417_left_eq : splitChild? row36647Orientation.signs box36647_12_gram417_run16 0 0 5 6 (137670265682877) false = box36647_12_gram417_left := by decide +kernel

private def box36647_12_gram417_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram417_run16 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram417_right : Option (Grid 11) := box36647_12_gram417_rightRows.map Grid.ofRows
private theorem box36647_12_gram417_right_eq : splitChild? row36647Orientation.signs box36647_12_gram417_run16 0 0 5 6 (137670265682877) true = box36647_12_gram417_right := by decide +kernel

private def box36647_12_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram417_left.bind (run row36647Orientation.signs 8 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021a465a2654265a1652165956461546152))).map Grid.toRows)
private def box36647_12_gram418_run0 : Option (Grid 11) := box36647_12_gram418_run0Rows.map Grid.ofRows
private theorem box36647_12_gram418_run0_eq : (box36647_12_gram417_left.bind (run row36647Orientation.signs 8 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021a465a2654265a1652165956461546152)) = box36647_12_gram418_run0 := by decide +kernel

private def box36647_12_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram418_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021))).map Grid.toRows)
private def box36647_12_gram418_run8 : Option (Grid 11) := box36647_12_gram418_run8Rows.map Grid.ofRows
private theorem box36647_12_gram418_run8_eq : (box36647_12_gram418_run0.bind (run row36647Orientation.signs 8 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021)) = box36647_12_gram418_run8 := by decide +kernel

private def box36647_12_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram418_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a452a0614051804181a942a6985460525061))).map Grid.toRows)
private def box36647_12_gram418_run16 : Option (Grid 11) := box36647_12_gram418_run16Rows.map Grid.ofRows
private theorem box36647_12_gram418_run16_eq : (box36647_12_gram418_run8.bind (run row36647Orientation.signs 8 0x5042504140a8a452a0614051804181a942a6985460525061)) = box36647_12_gram418_run16 := by decide +kernel

private def box36647_12_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram418_run16.bind (run row36647Orientation.signs 4 0x5042504140a8a452))).map Grid.toRows)
private def box36647_12_gram418_run24 : Option (Grid 11) := box36647_12_gram418_run24Rows.map Grid.ofRows
private theorem box36647_12_gram418_run24_eq : (box36647_12_gram418_run16.bind (run row36647Orientation.signs 4 0x5042504140a8a452)) = box36647_12_gram418_run24 := by decide +kernel

private theorem box36647_12_gram418_run : box36647_12_gram417_left.bind (run row36647Orientation.signs 28 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021a465a2654265a1652165956461546152) = box36647_12_gram418_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021a465a2654265a1652165956461546152 box36647_12_gram418_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021 box36647_12_gram418_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x5042504140a8a452a0614051804181a942a6985460525061 box36647_12_gram418_run16_eq (box36647_12_gram418_run24_eq)))

def box36647_12_gram418 : Tree 11 := .close 28 0x5042504140a8a452a0614051804181a942a6985460525061405185a9985485a9a4526052a9615021a465a2654265a1652165956461546152
private theorem box36647_12_gram418_checked : box36647_12_gram418.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram417_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram418_run (by decide +kernel)

private def box36647_12_gram419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram417_right.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a96150619276a465a26542659564215476526152))).map Grid.toRows)
private def box36647_12_gram419_run0 : Option (Grid 11) := box36647_12_gram419_run0Rows.map Grid.ofRows
private theorem box36647_12_gram419_run0_eq : (box36647_12_gram417_right.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a96150619276a465a26542659564215476526152)) = box36647_12_gram419_run0 := by decide +kernel

private def box36647_12_gram419_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run0.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a9615061))).map Grid.toRows)
private def box36647_12_gram419_run8 : Option (Grid 11) := box36647_12_gram419_run8Rows.map Grid.ofRows
private theorem box36647_12_gram419_run8_eq : (box36647_12_gram419_run0.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a9615061)) = box36647_12_gram419_run8 := by decide +kernel

private def box36647_12_gram419_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run8.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296))).map Grid.toRows)
private def box36647_12_gram419_run16 : Option (Grid 11) := box36647_12_gram419_run16Rows.map Grid.ofRows
private theorem box36647_12_gram419_run16_eq : (box36647_12_gram419_run8.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296)) = box36647_12_gram419_run16 := by decide +kernel

private def box36647_12_gram419_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run16.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154))).map Grid.toRows)
private def box36647_12_gram419_run24 : Option (Grid 11) := box36647_12_gram419_run24Rows.map Grid.ofRows
private theorem box36647_12_gram419_run24_eq : (box36647_12_gram419_run16.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154)) = box36647_12_gram419_run24 := by decide +kernel

private def box36647_12_gram419_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run24.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a961))).map Grid.toRows)
private def box36647_12_gram419_run32 : Option (Grid 11) := box36647_12_gram419_run32Rows.map Grid.ofRows
private theorem box36647_12_gram419_run32_eq : (box36647_12_gram419_run24.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a961)) = box36647_12_gram419_run32 := by decide +kernel

private def box36647_12_gram419_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run32.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392))).map Grid.toRows)
private def box36647_12_gram419_run40 : Option (Grid 11) := box36647_12_gram419_run40Rows.map Grid.ofRows
private theorem box36647_12_gram419_run40_eq : (box36647_12_gram419_run32.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392)) = box36647_12_gram419_run40 := by decide +kernel

private def box36647_12_gram419_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run40.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270))).map Grid.toRows)
private def box36647_12_gram419_run48 : Option (Grid 11) := box36647_12_gram419_run48Rows.map Grid.ofRows
private theorem box36647_12_gram419_run48_eq : (box36647_12_gram419_run40.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270)) = box36647_12_gram419_run48 := by decide +kernel

private def box36647_12_gram419_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run48.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a342))).map Grid.toRows)
private def box36647_12_gram419_run56 : Option (Grid 11) := box36647_12_gram419_run56Rows.map Grid.ofRows
private theorem box36647_12_gram419_run56_eq : (box36647_12_gram419_run48.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a342)) = box36647_12_gram419_run56 := by decide +kernel

private def box36647_12_gram419_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run56.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085))).map Grid.toRows)
private def box36647_12_gram419_run64 : Option (Grid 11) := box36647_12_gram419_run64Rows.map Grid.ofRows
private theorem box36647_12_gram419_run64_eq : (box36647_12_gram419_run56.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085)) = box36647_12_gram419_run64 := by decide +kernel

private def box36647_12_gram419_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run64.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a4603240))).map Grid.toRows)
private def box36647_12_gram419_run72 : Option (Grid 11) := box36647_12_gram419_run72Rows.map Grid.ofRows
private theorem box36647_12_gram419_run72_eq : (box36647_12_gram419_run64.bind (run row36647Orientation.signs 8 0x40a24082a052805240525042a43232a15041a4603240)) = box36647_12_gram419_run72 := by decide +kernel

private def box36647_12_gram419_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram419_run72.bind (run row36647Orientation.signs 3 0x40a24082a052))).map Grid.toRows)
private def box36647_12_gram419_run80 : Option (Grid 11) := box36647_12_gram419_run80Rows.map Grid.ofRows
private theorem box36647_12_gram419_run80_eq : (box36647_12_gram419_run72.bind (run row36647Orientation.signs 3 0x40a24082a052)) = box36647_12_gram419_run80 := by decide +kernel

private theorem box36647_12_gram419_run : box36647_12_gram417_right.bind (run row36647Orientation.signs 83 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a96150619276a465a26542659564215476526152) = box36647_12_gram419_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a96150619276a465a26542659564215476526152 box36647_12_gram419_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a9615061 box36647_12_gram419_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296 box36647_12_gram419_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154 box36647_12_gram419_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a961 box36647_12_gram419_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392 box36647_12_gram419_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270 box36647_12_gram419_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a342 box36647_12_gram419_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085 box36647_12_gram419_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x40a24082a052805240525042a43232a15041a4603240 box36647_12_gram419_run72_eq (box36647_12_gram419_run80_eq))))))))))

def box36647_12_gram419 : Tree 11 := .close 83 0x40a24082a052805240525042a43232a15041a46032403140a120a210821082a943a840a84085a16531849854815421548054a083a3424081a961a06150614051804150213270821085a943a84296985481542154a392937295627062a4526152605292a1a9615061405185a94296a165985492546154215461529542a9615021327085a94296925491542154706261526052a96150619276a465a26542659564215476526152
private theorem box36647_12_gram419_checked : box36647_12_gram419.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram417_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram419_run (by decide +kernel)

def box36647_12_gram417 : Tree 11 := .split 20 0xa0524251502181a92154a961425121a94265a964925491546152425142a621a6a465619498649564 5 6 (137670265682877) box36647_12_gram418 box36647_12_gram419
private theorem box36647_12_gram417_checked : box36647_12_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram411_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram417_run box36647_12_gram417_left_eq box36647_12_gram417_right_eq box36647_12_gram418_checked box36647_12_gram419_checked

def box36647_12_gram411 : Tree 11 := .split 2 0x91549564 4 6 (-187378836967209) box36647_12_gram412 box36647_12_gram417
private theorem box36647_12_gram411_checked : box36647_12_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram410_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram411_run box36647_12_gram411_left_eq box36647_12_gram411_right_eq box36647_12_gram412_checked box36647_12_gram417_checked

private def box36647_12_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram410_right.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564))).map Grid.toRows)
private def box36647_12_gram420_run0 : Option (Grid 11) := box36647_12_gram420_run0Rows.map Grid.ofRows
private theorem box36647_12_gram420_run0_eq : (box36647_12_gram410_right.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564)) = box36647_12_gram420_run0 := by decide +kernel

private def box36647_12_gram420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram420_run0.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961))).map Grid.toRows)
private def box36647_12_gram420_run8 : Option (Grid 11) := box36647_12_gram420_run8Rows.map Grid.ofRows
private theorem box36647_12_gram420_run8_eq : (box36647_12_gram420_run0.bind (run row36647Orientation.signs 8 0x825442512154425121a9429692a1a961)) = box36647_12_gram420_run8 := by decide +kernel

private theorem box36647_12_gram420_run : box36647_12_gram410_right.bind (run row36647Orientation.signs 16 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564) = box36647_12_gram420_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564 box36647_12_gram420_run0_eq (box36647_12_gram420_run8_eq)

private def box36647_12_gram420_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram420_run8 0 0 4 6 (-187378836967209) false).map Grid.toRows)
private def box36647_12_gram420_left : Option (Grid 11) := box36647_12_gram420_leftRows.map Grid.ofRows
private theorem box36647_12_gram420_left_eq : splitChild? row36647Orientation.signs box36647_12_gram420_run8 0 0 4 6 (-187378836967209) false = box36647_12_gram420_left := by decide +kernel

private def box36647_12_gram420_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram420_run8 0 0 4 6 (-187378836967209) true).map Grid.toRows)
private def box36647_12_gram420_right : Option (Grid 11) := box36647_12_gram420_rightRows.map Grid.ofRows
private theorem box36647_12_gram420_right_eq : splitChild? row36647Orientation.signs box36647_12_gram420_run8 0 0 4 6 (-187378836967209) true = box36647_12_gram420_right := by decide +kernel

private def box36647_12_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram420_left.bind (run row36647Orientation.signs 8 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a06261526052a49674659864956486542154))).map Grid.toRows)
private def box36647_12_gram421_run0 : Option (Grid 11) := box36647_12_gram421_run0Rows.map Grid.ofRows
private theorem box36647_12_gram421_run0_eq : (box36647_12_gram420_left.bind (run row36647Orientation.signs 8 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a06261526052a49674659864956486542154)) = box36647_12_gram421_run0 := by decide +kernel

private def box36647_12_gram421_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram421_run0.bind (run row36647Orientation.signs 8 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a062))).map Grid.toRows)
private def box36647_12_gram421_run8 : Option (Grid 11) := box36647_12_gram421_run8Rows.map Grid.ofRows
private theorem box36647_12_gram421_run8_eq : (box36647_12_gram421_run0.bind (run row36647Orientation.signs 8 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a062)) = box36647_12_gram421_run8 := by decide +kernel

private def box36647_12_gram421_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram421_run8.bind (run row36647Orientation.signs 8 0x5061749642967694925421546152749642969276769492542154749642969276))).map Grid.toRows)
private def box36647_12_gram421_run16 : Option (Grid 11) := box36647_12_gram421_run16Rows.map Grid.ofRows
private theorem box36647_12_gram421_run16_eq : (box36647_12_gram421_run8.bind (run row36647Orientation.signs 8 0x5061749642967694925421546152749642969276769492542154749642969276)) = box36647_12_gram421_run16 := by decide +kernel

private def box36647_12_gram421_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram421_run16.bind (run row36647Orientation.signs 8 0x50617496429676949254215461527496))).map Grid.toRows)
private def box36647_12_gram421_run24 : Option (Grid 11) := box36647_12_gram421_run24Rows.map Grid.ofRows
private theorem box36647_12_gram421_run24_eq : (box36647_12_gram421_run16.bind (run row36647Orientation.signs 8 0x50617496429676949254215461527496)) = box36647_12_gram421_run24 := by decide +kernel

private theorem box36647_12_gram421_run : box36647_12_gram420_left.bind (run row36647Orientation.signs 32 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a06261526052a49674659864956486542154) = box36647_12_gram421_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a06261526052a49674659864956486542154 box36647_12_gram421_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a062 box36647_12_gram421_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x5061749642967694925421546152749642969276769492542154749642969276 box36647_12_gram421_run16_eq (box36647_12_gram421_run24_eq)))

private def box36647_12_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram421_run24 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram421_left : Option (Grid 11) := box36647_12_gram421_leftRows.map Grid.ofRows
private theorem box36647_12_gram421_left_eq : splitChild? row36647Orientation.signs box36647_12_gram421_run24 0 0 5 6 (137670265682877) false = box36647_12_gram421_left := by decide +kernel

private def box36647_12_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram421_run24 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram421_right : Option (Grid 11) := box36647_12_gram421_rightRows.map Grid.ofRows
private theorem box36647_12_gram421_right_eq : splitChild? row36647Orientation.signs box36647_12_gram421_run24 0 0 5 6 (137670265682877) true = box36647_12_gram421_right := by decide +kernel

private def box36647_12_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram421_left.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296a265769492549154215495626152a961))).map Grid.toRows)
private def box36647_12_gram422_run0 : Option (Grid 11) := box36647_12_gram422_run0Rows.map Grid.ofRows
private theorem box36647_12_gram422_run0_eq : (box36647_12_gram421_left.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296a265769492549154215495626152a961)) = box36647_12_gram422_run0 := by decide +kernel

private def box36647_12_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run0.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296))).map Grid.toRows)
private def box36647_12_gram422_run8 : Option (Grid 11) := box36647_12_gram422_run8Rows.map Grid.ofRows
private theorem box36647_12_gram422_run8_eq : (box36647_12_gram422_run0.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296)) = box36647_12_gram422_run8 := by decide +kernel

private def box36647_12_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run8.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a9749642969276769498549154215495627062))).map Grid.toRows)
private def box36647_12_gram422_run16 : Option (Grid 11) := box36647_12_gram422_run16Rows.map Grid.ofRows
private theorem box36647_12_gram422_run16_eq : (box36647_12_gram422_run8.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a9749642969276769498549154215495627062)) = box36647_12_gram422_run16 := by decide +kernel

private def box36647_12_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run16.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496))).map Grid.toRows)
private def box36647_12_gram422_run24 : Option (Grid 11) := box36647_12_gram422_run24Rows.map Grid.ofRows
private theorem box36647_12_gram422_run24_eq : (box36647_12_gram422_run16.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496)) = box36647_12_gram422_run24 := by decide +kernel

private def box36647_12_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run24.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a9749692767694))).map Grid.toRows)
private def box36647_12_gram422_run32 : Option (Grid 11) := box36647_12_gram422_run32Rows.map Grid.ofRows
private theorem box36647_12_gram422_run32_eq : (box36647_12_gram422_run24.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a9749692767694)) = box36647_12_gram422_run32 := by decide +kernel

private def box36647_12_gram422_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run32.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a16576949854956261526052))).map Grid.toRows)
private def box36647_12_gram422_run40 : Option (Grid 11) := box36647_12_gram422_run40Rows.map Grid.ofRows
private theorem box36647_12_gram422_run40_eq : (box36647_12_gram422_run32.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a16576949854956261526052)) = box36647_12_gram422_run40 := by decide +kernel

private def box36647_12_gram422_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run40.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a9))).map Grid.toRows)
private def box36647_12_gram422_run48 : Option (Grid 11) := box36647_12_gram422_run48Rows.map Grid.ofRows
private theorem box36647_12_gram422_run48_eq : (box36647_12_gram422_run40.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a9)) = box36647_12_gram422_run48 := by decide +kernel

private def box36647_12_gram422_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run48.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a392938295627062))).map Grid.toRows)
private def box36647_12_gram422_run56 : Option (Grid 11) := box36647_12_gram422_run56Rows.map Grid.ofRows
private theorem box36647_12_gram422_run56_eq : (box36647_12_gram422_run48.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a392938295627062)) = box36647_12_gram422_run56 := by decide +kernel

private def box36647_12_gram422_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run56.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342))).map Grid.toRows)
private def box36647_12_gram422_run64 : Option (Grid 11) := box36647_12_gram422_run64Rows.map Grid.ofRows
private theorem box36647_12_gram422_run64_eq : (box36647_12_gram422_run56.bind (run row36647Orientation.signs 8 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342)) = box36647_12_gram422_run64 := by decide +kernel

private def box36647_12_gram422_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run64.bind (run row36647Orientation.signs 8 0x8230321082a9985432543154539780413160))).map Grid.toRows)
private def box36647_12_gram422_run72 : Option (Grid 11) := box36647_12_gram422_run72Rows.map Grid.ofRows
private theorem box36647_12_gram422_run72_eq : (box36647_12_gram422_run64.bind (run row36647Orientation.signs 8 0x8230321082a9985432543154539780413160)) = box36647_12_gram422_run72 := by decide +kernel

private def box36647_12_gram422_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram422_run72.bind (run row36647Orientation.signs 1 0x8230))).map Grid.toRows)
private def box36647_12_gram422_run80 : Option (Grid 11) := box36647_12_gram422_run80Rows.map Grid.ofRows
private theorem box36647_12_gram422_run80_eq : (box36647_12_gram422_run72.bind (run row36647Orientation.signs 1 0x8230)) = box36647_12_gram422_run80 := by decide +kernel

private theorem box36647_12_gram422_run : box36647_12_gram421_left.bind (run row36647Orientation.signs 81 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296a265769492549154215495626152a961) = box36647_12_gram422_run80 :=
  run_from_eq row36647Orientation.signs 8 73 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296a265769492549154215495626152a961 box36647_12_gram422_run0_eq (run_from_eq row36647Orientation.signs 8 65 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296 box36647_12_gram422_run8_eq (run_from_eq row36647Orientation.signs 8 57 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a9749642969276769498549154215495627062 box36647_12_gram422_run16_eq (run_from_eq row36647Orientation.signs 8 49 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496 box36647_12_gram422_run24_eq (run_from_eq row36647Orientation.signs 8 41 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a9749692767694 box36647_12_gram422_run32_eq (run_from_eq row36647Orientation.signs 8 33 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a16576949854956261526052 box36647_12_gram422_run40_eq (run_from_eq row36647Orientation.signs 8 25 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a9 box36647_12_gram422_run48_eq (run_from_eq row36647Orientation.signs 8 17 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a392938295627062 box36647_12_gram422_run56_eq (run_from_eq row36647Orientation.signs 8 9 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342 box36647_12_gram422_run64_eq (run_from_eq row36647Orientation.signs 8 1 0x8230321082a9985432543154539780413160 box36647_12_gram422_run72_eq (box36647_12_gram422_run80_eq))))))))))

def box36647_12_gram422 : Tree 11 := .close 81 0x8230321082a998543254315453978041316085a993a863a843a89854a34243a8a342327085a942968154a3929382956270628652a452605292a1a9615061405182a942969276a1657694985495626152605292a1a9615021312085a97496927676949854215443726152a961327085a97496429692767694985491542154956270626152605292a1a961506185a974964296a265769492549154215495626152a961
private theorem box36647_12_gram422_checked : box36647_12_gram422.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram421_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram422_run (by decide +kernel)

private def box36647_12_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram421_right.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564905490629542a9615061405150213120))).map Grid.toRows)
private def box36647_12_gram423_run0 : Option (Grid 11) := box36647_12_gram423_run0Rows.map Grid.ofRows
private theorem box36647_12_gram423_run0_eq : (box36647_12_gram421_right.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564905490629542a9615061405150213120)) = box36647_12_gram423_run0 := by decide +kernel

private def box36647_12_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram423_run0.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564))).map Grid.toRows)
private def box36647_12_gram423_run8 : Option (Grid 11) := box36647_12_gram423_run8Rows.map Grid.ofRows
private theorem box36647_12_gram423_run8_eq : (box36647_12_gram423_run0.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564)) = box36647_12_gram423_run8 := by decide +kernel

private def box36647_12_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram423_run8.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152))).map Grid.toRows)
private def box36647_12_gram423_run16 : Option (Grid 11) := box36647_12_gram423_run16Rows.map Grid.ofRows
private theorem box36647_12_gram423_run16_eq : (box36647_12_gram423_run8.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152)) = box36647_12_gram423_run16 := by decide +kernel

private def box36647_12_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram423_run16.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184))).map Grid.toRows)
private def box36647_12_gram423_run24 : Option (Grid 11) := box36647_12_gram423_run24Rows.map Grid.ofRows
private theorem box36647_12_gram423_run24_eq : (box36647_12_gram423_run16.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184)) = box36647_12_gram423_run24 := by decide +kernel

private def box36647_12_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram423_run24.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342))).map Grid.toRows)
private def box36647_12_gram423_run32 : Option (Grid 11) := box36647_12_gram423_run32Rows.map Grid.ofRows
private theorem box36647_12_gram423_run32_eq : (box36647_12_gram423_run24.bind (run row36647Orientation.signs 8 0xa120a210a19591542154a0839562a342)) = box36647_12_gram423_run32 := by decide +kernel

private theorem box36647_12_gram423_run : box36647_12_gram421_right.bind (run row36647Orientation.signs 40 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564905490629542a9615061405150213120) = box36647_12_gram423_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564905490629542a9615061405150213120 box36647_12_gram423_run0_eq (run_from_eq row36647Orientation.signs 8 24 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564 box36647_12_gram423_run8_eq (run_from_eq row36647Orientation.signs 8 16 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152 box36647_12_gram423_run16_eq (run_from_eq row36647Orientation.signs 8 8 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184 box36647_12_gram423_run24_eq (box36647_12_gram423_run32_eq))))

def box36647_12_gram423 : Tree 11 := .close 40 0xa120a210a19591542154a0839562a342a04292a14081a9618041321042963184925491548154a0924382437290626152605292a185a982a9a4657465a2659564905490629542a9615061405150213120
private theorem box36647_12_gram423_checked : box36647_12_gram423.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram421_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram423_run (by decide +kernel)

def box36647_12_gram421 : Tree 11 := .split 32 0x5061749642967694925421546152749642969276769492542154749642969276769492a1a96181a9749676949154a06261526052a49674659864956486542154 5 6 (137670265682877) box36647_12_gram422 box36647_12_gram423
private theorem box36647_12_gram421_checked : box36647_12_gram421.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram420_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram421_run box36647_12_gram421_left_eq box36647_12_gram421_right_eq box36647_12_gram422_checked box36647_12_gram423_checked

private def box36647_12_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram420_right.bind (run row36647Orientation.signs 8 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a942966194925491544296925498649564a06261526052))).map Grid.toRows)
private def box36647_12_gram424_run0 : Option (Grid 11) := box36647_12_gram424_run0Rows.map Grid.ofRows
private theorem box36647_12_gram424_run0_eq : (box36647_12_gram420_right.bind (run row36647Orientation.signs 8 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a942966194925491544296925498649564a06261526052)) = box36647_12_gram424_run0 := by decide +kernel

private def box36647_12_gram424_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram424_run0.bind (run row36647Orientation.signs 8 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a9429661949254))).map Grid.toRows)
private def box36647_12_gram424_run8 : Option (Grid 11) := box36647_12_gram424_run8Rows.map Grid.ofRows
private theorem box36647_12_gram424_run8_eq : (box36647_12_gram424_run0.bind (run row36647Orientation.signs 8 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a9429661949254)) = box36647_12_gram424_run8 := by decide +kernel

private def box36647_12_gram424_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram424_run8.bind (run row36647Orientation.signs 8 0x312085a942969854925421546152a96185a942969254215461529542))).map Grid.toRows)
private def box36647_12_gram424_run16 : Option (Grid 11) := box36647_12_gram424_run16Rows.map Grid.ofRows
private theorem box36647_12_gram424_run16_eq : (box36647_12_gram424_run8.bind (run row36647Orientation.signs 8 0x312085a942969854925421546152a96185a942969254215461529542)) = box36647_12_gram424_run16 := by decide +kernel

private def box36647_12_gram424_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram424_run16.bind (run row36647Orientation.signs 6 0x312085a94296985492542154))).map Grid.toRows)
private def box36647_12_gram424_run24 : Option (Grid 11) := box36647_12_gram424_run24Rows.map Grid.ofRows
private theorem box36647_12_gram424_run24_eq : (box36647_12_gram424_run16.bind (run row36647Orientation.signs 6 0x312085a94296985492542154)) = box36647_12_gram424_run24 := by decide +kernel

private theorem box36647_12_gram424_run : box36647_12_gram420_right.bind (run row36647Orientation.signs 30 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a942966194925491544296925498649564a06261526052) = box36647_12_gram424_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a942966194925491544296925498649564a06261526052 box36647_12_gram424_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a9429661949254 box36647_12_gram424_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x312085a942969854925421546152a96185a942969254215461529542 box36647_12_gram424_run16_eq (box36647_12_gram424_run24_eq)))

private def box36647_12_gram424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram424_run24 0 0 5 6 (137670265682877) false).map Grid.toRows)
private def box36647_12_gram424_left : Option (Grid 11) := box36647_12_gram424_leftRows.map Grid.ofRows
private theorem box36647_12_gram424_left_eq : splitChild? row36647Orientation.signs box36647_12_gram424_run24 0 0 5 6 (137670265682877) false = box36647_12_gram424_left := by decide +kernel

private def box36647_12_gram424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram424_run24 0 0 5 6 (137670265682877) true).map Grid.toRows)
private def box36647_12_gram424_right : Option (Grid 11) := box36647_12_gram424_rightRows.map Grid.ofRows
private theorem box36647_12_gram424_right_eq : splitChild? row36647Orientation.signs box36647_12_gram424_run24 0 0 5 6 (137670265682877) true = box36647_12_gram424_right := by decide +kernel

private def box36647_12_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram424_left.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165216598546154765261526052a9615021))).map Grid.toRows)
private def box36647_12_gram425_run0 : Option (Grid 11) := box36647_12_gram425_run0Rows.map Grid.ofRows
private theorem box36647_12_gram425_run0_eq : (box36647_12_gram424_left.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165216598546154765261526052a9615021)) = box36647_12_gram425_run0 := by decide +kernel

private def box36647_12_gram425_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram425_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165))).map Grid.toRows)
private def box36647_12_gram425_run8 : Option (Grid 11) := box36647_12_gram425_run8Rows.map Grid.ofRows
private theorem box36647_12_gram425_run8_eq : (box36647_12_gram425_run0.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165)) = box36647_12_gram425_run8 := by decide +kernel

private def box36647_12_gram425_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram425_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a9615061))).map Grid.toRows)
private def box36647_12_gram425_run16 : Option (Grid 11) := box36647_12_gram425_run16Rows.map Grid.ofRows
private theorem box36647_12_gram425_run16_eq : (box36647_12_gram425_run8.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a9615061)) = box36647_12_gram425_run16 := by decide +kernel

private def box36647_12_gram425_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram425_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a392))).map Grid.toRows)
private def box36647_12_gram425_run24 : Option (Grid 11) := box36647_12_gram425_run24Rows.map Grid.ofRows
private theorem box36647_12_gram425_run24_eq : (box36647_12_gram425_run16.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a392)) = box36647_12_gram425_run24 := by decide +kernel

private def box36647_12_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram425_run24.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a9))).map Grid.toRows)
private def box36647_12_gram425_run32 : Option (Grid 11) := box36647_12_gram425_run32Rows.map Grid.ofRows
private theorem box36647_12_gram425_run32_eq : (box36647_12_gram425_run24.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a9)) = box36647_12_gram425_run32 := by decide +kernel

private def box36647_12_gram425_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram425_run32.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452))).map Grid.toRows)
private def box36647_12_gram425_run40 : Option (Grid 11) := box36647_12_gram425_run40Rows.map Grid.ofRows
private theorem box36647_12_gram425_run40_eq : (box36647_12_gram425_run32.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452)) = box36647_12_gram425_run40 := by decide +kernel

private def box36647_12_gram425_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram425_run40.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a342504250413240))).map Grid.toRows)
private def box36647_12_gram425_run48 : Option (Grid 11) := box36647_12_gram425_run48Rows.map Grid.ofRows
private theorem box36647_12_gram425_run48_eq : (box36647_12_gram425_run40.bind (run row36647Orientation.signs 8 0x50a660a5a0836052a342504250413240)) = box36647_12_gram425_run48 := by decide +kernel

private theorem box36647_12_gram425_run : box36647_12_gram424_left.bind (run row36647Orientation.signs 56 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165216598546154765261526052a9615021) = box36647_12_gram425_run48 :=
  run_from_eq row36647Orientation.signs 8 48 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165216598546154765261526052a9615021 box36647_12_gram425_run0_eq (run_from_eq row36647Orientation.signs 8 40 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165 box36647_12_gram425_run8_eq (run_from_eq row36647Orientation.signs 8 32 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a9615061 box36647_12_gram425_run16_eq (run_from_eq row36647Orientation.signs 8 24 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a392 box36647_12_gram425_run24_eq (run_from_eq row36647Orientation.signs 8 16 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a9 box36647_12_gram425_run32_eq (run_from_eq row36647Orientation.signs 8 8 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452 box36647_12_gram425_run40_eq (box36647_12_gram425_run48_eq))))))

def box36647_12_gram425 : Tree 11 := .close 56 0x50a660a5a0836052a34250425041324043a840a84296927640858054a083a452a34292a14081a06150618041327085a981a943a8429676a598549154a792a39295627062a452605293a192a1a96150614051502185a942a69276a465a265a165216598546154765261526052a9615021
private theorem box36647_12_gram425_checked : box36647_12_gram425.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram424_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram425_run (by decide +kernel)

private def box36647_12_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram424_right.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a26571659564985492548154956270627652615260529542a961506140515021))).map Grid.toRows)
private def box36647_12_gram426_run0 : Option (Grid 11) := box36647_12_gram426_run0Rows.map Grid.ofRows
private theorem box36647_12_gram426_run0_eq : (box36647_12_gram424_right.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a26571659564985492548154956270627652615260529542a961506140515021)) = box36647_12_gram426_run0 := by decide +kernel

private def box36647_12_gram426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram426_run0.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a2657165956498549254815495627062))).map Grid.toRows)
private def box36647_12_gram426_run8 : Option (Grid 11) := box36647_12_gram426_run8Rows.map Grid.ofRows
private theorem box36647_12_gram426_run8_eq : (box36647_12_gram426_run0.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a2657165956498549254815495627062)) = box36647_12_gram426_run8 := by decide +kernel

private def box36647_12_gram426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram426_run8.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276))).map Grid.toRows)
private def box36647_12_gram426_run16 : Option (Grid 11) := box36647_12_gram426_run16Rows.map Grid.ofRows
private theorem box36647_12_gram426_run16_eq : (box36647_12_gram426_run8.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276)) = box36647_12_gram426_run16 := by decide +kernel

private def box36647_12_gram426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram426_run16.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452))).map Grid.toRows)
private def box36647_12_gram426_run24 : Option (Grid 11) := box36647_12_gram426_run24Rows.map Grid.ofRows
private theorem box36647_12_gram426_run24_eq : (box36647_12_gram426_run16.bind (run row36647Orientation.signs 8 0xa120a210a165a065a0836152a3422154805443824372a452)) = box36647_12_gram426_run24 := by decide +kernel

private def box36647_12_gram426_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram426_run24.bind (run row36647Orientation.signs 4 0xa120a210a165a065))).map Grid.toRows)
private def box36647_12_gram426_run32 : Option (Grid 11) := box36647_12_gram426_run32Rows.map Grid.ofRows
private theorem box36647_12_gram426_run32_eq : (box36647_12_gram426_run24.bind (run row36647Orientation.signs 4 0xa120a210a165a065)) = box36647_12_gram426_run32 := by decide +kernel

private theorem box36647_12_gram426_run : box36647_12_gram424_right.bind (run row36647Orientation.signs 36 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a26571659564985492548154956270627652615260529542a961506140515021) = box36647_12_gram426_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a26571659564985492548154956270627652615260529542a961506140515021 box36647_12_gram426_run0_eq (run_from_eq row36647Orientation.signs 8 20 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a2657165956498549254815495627062 box36647_12_gram426_run8_eq (run_from_eq row36647Orientation.signs 8 12 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276 box36647_12_gram426_run16_eq (run_from_eq row36647Orientation.signs 8 4 0xa120a210a165a065a0836152a3422154805443824372a452 box36647_12_gram426_run24_eq (box36647_12_gram426_run32_eq))))

def box36647_12_gram426 : Tree 11 := .close 36 0xa120a210a165a065a0836152a3422154805443824372a452745140518041327085a982a942969276a26571659564985492548154956270627652615260529542a961506140515021
private theorem box36647_12_gram426_checked : box36647_12_gram426.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram424_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram426_run (by decide +kernel)

def box36647_12_gram424 : Tree 11 := .split 30 0x312085a942969854925421546152a96185a942969254215461529542a96142969254215481a942966194925491544296925498649564a06261526052 5 6 (137670265682877) box36647_12_gram425 box36647_12_gram426
private theorem box36647_12_gram424_checked : box36647_12_gram424.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram420_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram424_run box36647_12_gram424_left_eq box36647_12_gram424_right_eq box36647_12_gram425_checked box36647_12_gram426_checked

def box36647_12_gram420 : Tree 11 := .split 16 0x825442512154425121a9429692a1a961615221a96194a964915482a6a4659564 4 6 (-187378836967209) box36647_12_gram421 box36647_12_gram424
private theorem box36647_12_gram420_checked : box36647_12_gram420.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram410_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram420_run box36647_12_gram420_left_eq box36647_12_gram420_right_eq box36647_12_gram421_checked box36647_12_gram424_checked

def box36647_12_gram410 : Tree 11 := .split 3 0x85a69276a265 4 5 (63107408756382) box36647_12_gram411 box36647_12_gram420
theorem box36647_12_gram410_checked : box36647_12_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram384_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram410_run box36647_12_gram410_left_eq box36647_12_gram410_right_eq box36647_12_gram411_checked box36647_12_gram420_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
