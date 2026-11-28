module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_4_gram232_run : box36647_4_gram210_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram210_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram210_right

private def box36647_4_gram232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram210_right 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram232_left : Option (Grid 11) := box36647_4_gram232_leftRows.map Grid.ofRows
private theorem box36647_4_gram232_left_eq : splitChild? row36647Orientation.signs box36647_4_gram210_right 0 0 4 6 (-170735203596236) false = box36647_4_gram232_left := by decide +kernel

private def box36647_4_gram232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram210_right 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram232_right : Option (Grid 11) := box36647_4_gram232_rightRows.map Grid.ofRows
private theorem box36647_4_gram232_right_eq : splitChild? row36647Orientation.signs box36647_4_gram210_right 0 0 4 6 (-170735203596236) true = box36647_4_gram232_right := by decide +kernel

private def box36647_4_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram232_left.bind (run row36647Orientation.signs 3 0xa49698648654))).map Grid.toRows)
private def box36647_4_gram233_run0 : Option (Grid 11) := box36647_4_gram233_run0Rows.map Grid.ofRows
private theorem box36647_4_gram233_run0_eq : (box36647_4_gram232_left.bind (run row36647Orientation.signs 3 0xa49698648654)) = box36647_4_gram233_run0 := by decide +kernel

private theorem box36647_4_gram233_run : box36647_4_gram232_left.bind (run row36647Orientation.signs 3 0xa49698648654) = box36647_4_gram233_run0 :=
  box36647_4_gram233_run0_eq

private def box36647_4_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram233_run0 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram233_left : Option (Grid 11) := box36647_4_gram233_leftRows.map Grid.ofRows
private theorem box36647_4_gram233_left_eq : splitChild? row36647Orientation.signs box36647_4_gram233_run0 0 0 5 6 (119471492268051) false = box36647_4_gram233_left := by decide +kernel

private def box36647_4_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram233_run0 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram233_right : Option (Grid 11) := box36647_4_gram233_rightRows.map Grid.ofRows
private theorem box36647_4_gram233_right_eq : splitChild? row36647Orientation.signs box36647_4_gram233_run0 0 0 5 6 (119471492268051) true = box36647_4_gram233_right := by decide +kernel

private def box36647_4_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram233_left.bind (run row36647Orientation.signs 2 0x42a6a265))).map Grid.toRows)
private def box36647_4_gram234_run0 : Option (Grid 11) := box36647_4_gram234_run0Rows.map Grid.ofRows
private theorem box36647_4_gram234_run0_eq : (box36647_4_gram233_left.bind (run row36647Orientation.signs 2 0x42a6a265)) = box36647_4_gram234_run0 := by decide +kernel

private theorem box36647_4_gram234_run : box36647_4_gram233_left.bind (run row36647Orientation.signs 2 0x42a6a265) = box36647_4_gram234_run0 :=
  box36647_4_gram234_run0_eq

private def box36647_4_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram234_run0 0 0 4 5 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram234_left : Option (Grid 11) := box36647_4_gram234_leftRows.map Grid.ofRows
private theorem box36647_4_gram234_left_eq : splitChild? row36647Orientation.signs box36647_4_gram234_run0 0 0 4 5 (81023708771912) false = box36647_4_gram234_left := by decide +kernel

private def box36647_4_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram234_run0 0 0 4 5 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram234_right : Option (Grid 11) := box36647_4_gram234_rightRows.map Grid.ofRows
private theorem box36647_4_gram234_right_eq : splitChild? row36647Orientation.signs box36647_4_gram234_run0 0 0 4 5 (81023708771912) true = box36647_4_gram234_right := by decide +kernel

private def box36647_4_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram234_left.bind (run row36647Orientation.signs 8 0x3120321061522154a0525021312042a62154a452425121a661949154a4659564))).map Grid.toRows)
private def box36647_4_gram235_run0 : Option (Grid 11) := box36647_4_gram235_run0Rows.map Grid.ofRows
private theorem box36647_4_gram235_run0_eq : (box36647_4_gram234_left.bind (run row36647Orientation.signs 8 0x3120321061522154a0525021312042a62154a452425121a661949154a4659564)) = box36647_4_gram235_run0 := by decide +kernel

private def box36647_4_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram235_run0.bind (run row36647Orientation.signs 8 0x3120321061522154a0525021312042a6))).map Grid.toRows)
private def box36647_4_gram235_run8 : Option (Grid 11) := box36647_4_gram235_run8Rows.map Grid.ofRows
private theorem box36647_4_gram235_run8_eq : (box36647_4_gram235_run0.bind (run row36647Orientation.signs 8 0x3120321061522154a0525021312042a6)) = box36647_4_gram235_run8 := by decide +kernel

private theorem box36647_4_gram235_run : box36647_4_gram234_left.bind (run row36647Orientation.signs 16 0x3120321061522154a0525021312042a62154a452425121a661949154a4659564) = box36647_4_gram235_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x3120321061522154a0525021312042a62154a452425121a661949154a4659564 box36647_4_gram235_run0_eq (box36647_4_gram235_run8_eq)

private def box36647_4_gram235_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram235_run8 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram235_left : Option (Grid 11) := box36647_4_gram235_leftRows.map Grid.ofRows
private theorem box36647_4_gram235_left_eq : splitChild? row36647Orientation.signs box36647_4_gram235_run8 0 0 4 6 (-183551131428282) false = box36647_4_gram235_left := by decide +kernel

private def box36647_4_gram235_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram235_run8 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram235_right : Option (Grid 11) := box36647_4_gram235_rightRows.map Grid.ofRows
private theorem box36647_4_gram235_right_eq : splitChild? row36647Orientation.signs box36647_4_gram235_run8 0 0 4 6 (-183551131428282) true = box36647_4_gram235_right := by decide +kernel

private def box36647_4_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram235_left.bind (run row36647Orientation.signs 8 0x85a686a598646052a9614051502185a691548541321081a686949564615431203210))).map Grid.toRows)
private def box36647_4_gram236_run0 : Option (Grid 11) := box36647_4_gram236_run0Rows.map Grid.ofRows
private theorem box36647_4_gram236_run0_eq : (box36647_4_gram235_left.bind (run row36647Orientation.signs 8 0x85a686a598646052a9614051502185a691548541321081a686949564615431203210)) = box36647_4_gram236_run0 := by decide +kernel

private def box36647_4_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram236_run0.bind (run row36647Orientation.signs 8 0x85a686a598646052a9614051502185a69154))).map Grid.toRows)
private def box36647_4_gram236_run8 : Option (Grid 11) := box36647_4_gram236_run8Rows.map Grid.ofRows
private theorem box36647_4_gram236_run8_eq : (box36647_4_gram236_run0.bind (run row36647Orientation.signs 8 0x85a686a598646052a9614051502185a69154)) = box36647_4_gram236_run8 := by decide +kernel

private def box36647_4_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram236_run8.bind (run row36647Orientation.signs 1 0x85a6))).map Grid.toRows)
private def box36647_4_gram236_run16 : Option (Grid 11) := box36647_4_gram236_run16Rows.map Grid.ofRows
private theorem box36647_4_gram236_run16_eq : (box36647_4_gram236_run8.bind (run row36647Orientation.signs 1 0x85a6)) = box36647_4_gram236_run16 := by decide +kernel

private theorem box36647_4_gram236_run : box36647_4_gram235_left.bind (run row36647Orientation.signs 17 0x85a686a598646052a9614051502185a691548541321081a686949564615431203210) = box36647_4_gram236_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x85a686a598646052a9614051502185a691548541321081a686949564615431203210 box36647_4_gram236_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x85a686a598646052a9614051502185a69154 box36647_4_gram236_run8_eq (box36647_4_gram236_run16_eq))

private def box36647_4_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram236_run16 0 0 5 6 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram236_left : Option (Grid 11) := box36647_4_gram236_leftRows.map Grid.ofRows
private theorem box36647_4_gram236_left_eq : splitChild? row36647Orientation.signs box36647_4_gram236_run16 0 0 5 6 (106655564436005) false = box36647_4_gram236_left := by decide +kernel

private def box36647_4_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram236_run16 0 0 5 6 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram236_right : Option (Grid 11) := box36647_4_gram236_rightRows.map Grid.ofRows
private theorem box36647_4_gram236_right_eq : splitChild? row36647Orientation.signs box36647_4_gram236_run16 0 0 5 6 (106655564436005) true = box36647_4_gram236_right := by decide +kernel

private def box36647_4_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram236_left.bind (run row36647Orientation.signs 8 0x615461526542546142a6a465a26561546152))).map Grid.toRows)
private def box36647_4_gram237_run0 : Option (Grid 11) := box36647_4_gram237_run0Rows.map Grid.ofRows
private theorem box36647_4_gram237_run0_eq : (box36647_4_gram236_left.bind (run row36647Orientation.signs 8 0x615461526542546142a6a465a26561546152)) = box36647_4_gram237_run0 := by decide +kernel

private def box36647_4_gram237_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram237_run0.bind (run row36647Orientation.signs 1 0x6154))).map Grid.toRows)
private def box36647_4_gram237_run8 : Option (Grid 11) := box36647_4_gram237_run8Rows.map Grid.ofRows
private theorem box36647_4_gram237_run8_eq : (box36647_4_gram237_run0.bind (run row36647Orientation.signs 1 0x6154)) = box36647_4_gram237_run8 := by decide +kernel

private theorem box36647_4_gram237_run : box36647_4_gram236_left.bind (run row36647Orientation.signs 9 0x615461526542546142a6a465a26561546152) = box36647_4_gram237_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x615461526542546142a6a465a26561546152 box36647_4_gram237_run0_eq (box36647_4_gram237_run8_eq)

def box36647_4_gram237 : Tree 11 := .close 9 0x615461526542546142a6a465a26561546152
private theorem box36647_4_gram237_checked : box36647_4_gram237.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram236_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram237_run (by decide +kernel)

private def box36647_4_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram236_right.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a165216595649154615461526052956150617651))).map Grid.toRows)
private def box36647_4_gram238_run0 : Option (Grid 11) := box36647_4_gram238_run0Rows.map Grid.ofRows
private theorem box36647_4_gram238_run0_eq : (box36647_4_gram236_right.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a165216595649154615461526052956150617651)) = box36647_4_gram238_run0 := by decide +kernel

private def box36647_4_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram238_run0.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a1652165))).map Grid.toRows)
private def box36647_4_gram238_run8 : Option (Grid 11) := box36647_4_gram238_run8Rows.map Grid.ofRows
private theorem box36647_4_gram238_run8_eq : (box36647_4_gram238_run0.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a1652165)) = box36647_4_gram238_run8 := by decide +kernel

private def box36647_4_gram238_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram238_run8.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a9))).map Grid.toRows)
private def box36647_4_gram238_run16 : Option (Grid 11) := box36647_4_gram238_run16Rows.map Grid.ofRows
private theorem box36647_4_gram238_run16_eq : (box36647_4_gram238_run8.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a9)) = box36647_4_gram238_run16 := by decide +kernel

private def box36647_4_gram238_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram238_run16.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a961))).map Grid.toRows)
private def box36647_4_gram238_run24 : Option (Grid 11) := box36647_4_gram238_run24Rows.map Grid.ofRows
private theorem box36647_4_gram238_run24_eq : (box36647_4_gram238_run16.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a961)) = box36647_4_gram238_run24 := by decide +kernel

private def box36647_4_gram238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram238_run24.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a853979164))).map Grid.toRows)
private def box36647_4_gram238_run32 : Option (Grid 11) := box36647_4_gram238_run32Rows.map Grid.ofRows
private theorem box36647_4_gram238_run32_eq : (box36647_4_gram238_run24.bind (run row36647Orientation.signs 8 0x438243523240821081a943a840a853979164)) = box36647_4_gram238_run32 := by decide +kernel

private def box36647_4_gram238_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram238_run32.bind (run row36647Orientation.signs 1 0x4382))).map Grid.toRows)
private def box36647_4_gram238_run40 : Option (Grid 11) := box36647_4_gram238_run40Rows.map Grid.ofRows
private theorem box36647_4_gram238_run40_eq : (box36647_4_gram238_run32.bind (run row36647Orientation.signs 1 0x4382)) = box36647_4_gram238_run40 := by decide +kernel

private theorem box36647_4_gram238_run : box36647_4_gram236_right.bind (run row36647Orientation.signs 41 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a165216595649154615461526052956150617651) = box36647_4_gram238_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a165216595649154615461526052956150617651 box36647_4_gram238_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a1652165 box36647_4_gram238_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a9 box36647_4_gram238_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a961 box36647_4_gram238_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x438243523240821081a943a840a853979164 box36647_4_gram238_run32_eq (box36647_4_gram238_run40_eq)))))

def box36647_4_gram238 : Tree 11 := .close 41 0x438243523240821081a943a840a85397916498549154a083a39293a192a14081a9619561806140518041a021502185a981a982a642a6927686a5a465a265a165216595649154615461526052956150617651
private theorem box36647_4_gram238_checked : box36647_4_gram238.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram236_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram238_run (by decide +kernel)

def box36647_4_gram236 : Tree 11 := .split 17 0x85a686a598646052a9614051502185a691548541321081a686949564615431203210 5 6 (106655564436005) box36647_4_gram237 box36647_4_gram238
private theorem box36647_4_gram236_checked : box36647_4_gram236.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram235_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram236_run box36647_4_gram236_left_eq box36647_4_gram236_right_eq box36647_4_gram237_checked box36647_4_gram238_checked

private def box36647_4_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram235_right.bind (run row36647Orientation.signs 3 0x615461526542))).map Grid.toRows)
private def box36647_4_gram239_run0 : Option (Grid 11) := box36647_4_gram239_run0Rows.map Grid.ofRows
private theorem box36647_4_gram239_run0_eq : (box36647_4_gram235_right.bind (run row36647Orientation.signs 3 0x615461526542)) = box36647_4_gram239_run0 := by decide +kernel

private theorem box36647_4_gram239_run : box36647_4_gram235_right.bind (run row36647Orientation.signs 3 0x615461526542) = box36647_4_gram239_run0 :=
  box36647_4_gram239_run0_eq

def box36647_4_gram239 : Tree 11 := .close 3 0x615461526542
private theorem box36647_4_gram239_checked : box36647_4_gram239.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram235_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram239_run (by decide +kernel)

def box36647_4_gram235 : Tree 11 := .split 16 0x3120321061522154a0525021312042a62154a452425121a661949154a4659564 4 6 (-183551131428282) box36647_4_gram236 box36647_4_gram239
private theorem box36647_4_gram235_checked : box36647_4_gram235.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram234_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram235_run box36647_4_gram235_left_eq box36647_4_gram235_right_eq box36647_4_gram236_checked box36647_4_gram239_checked

private def box36647_4_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram234_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_4_gram240_run0 : Option (Grid 11) := box36647_4_gram240_run0Rows.map Grid.ofRows
private theorem box36647_4_gram240_run0_eq : (box36647_4_gram234_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_4_gram240_run0 := by decide +kernel

private theorem box36647_4_gram240_run : box36647_4_gram234_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_4_gram240_run0 :=
  box36647_4_gram240_run0_eq

private def box36647_4_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram240_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram240_left : Option (Grid 11) := box36647_4_gram240_leftRows.map Grid.ofRows
private theorem box36647_4_gram240_left_eq : splitChild? row36647Orientation.signs box36647_4_gram240_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram240_left := by decide +kernel

private def box36647_4_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram240_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram240_right : Option (Grid 11) := box36647_4_gram240_rightRows.map Grid.ofRows
private theorem box36647_4_gram240_right_eq : splitChild? row36647Orientation.signs box36647_4_gram240_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram240_right := by decide +kernel

private def box36647_4_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram240_left.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496927674658694a9649864956486547654))).map Grid.toRows)
private def box36647_4_gram241_run0 : Option (Grid 11) := box36647_4_gram241_run0Rows.map Grid.ofRows
private theorem box36647_4_gram241_run0_eq : (box36647_4_gram240_left.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496927674658694a9649864956486547654)) = box36647_4_gram241_run0 := by decide +kernel

private def box36647_4_gram241_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_run0.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496))).map Grid.toRows)
private def box36647_4_gram241_run8 : Option (Grid 11) := box36647_4_gram241_run8Rows.map Grid.ofRows
private theorem box36647_4_gram241_run8_eq : (box36647_4_gram241_run0.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496)) = box36647_4_gram241_run8 := by decide +kernel

private def box36647_4_gram241_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_run8.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154))).map Grid.toRows)
private def box36647_4_gram241_run16 : Option (Grid 11) := box36647_4_gram241_run16Rows.map Grid.ofRows
private theorem box36647_4_gram241_run16_eq : (box36647_4_gram241_run8.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154)) = box36647_4_gram241_run16 := by decide +kernel

private def box36647_4_gram241_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_run16.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251))).map Grid.toRows)
private def box36647_4_gram241_run24 : Option (Grid 11) := box36647_4_gram241_run24Rows.map Grid.ofRows
private theorem box36647_4_gram241_run24_eq : (box36647_4_gram241_run16.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251)) = box36647_4_gram241_run24 := by decide +kernel

private def box36647_4_gram241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_run24.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a9613120))).map Grid.toRows)
private def box36647_4_gram241_run32 : Option (Grid 11) := box36647_4_gram241_run32Rows.map Grid.ofRows
private theorem box36647_4_gram241_run32_eq : (box36647_4_gram241_run24.bind (run row36647Orientation.signs 8 0x91546154854295613120321082a6429686a5618492a1a9613120)) = box36647_4_gram241_run32 := by decide +kernel

private def box36647_4_gram241_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_run32.bind (run row36647Orientation.signs 5 0x91546154854295613120))).map Grid.toRows)
private def box36647_4_gram241_run40 : Option (Grid 11) := box36647_4_gram241_run40Rows.map Grid.ofRows
private theorem box36647_4_gram241_run40_eq : (box36647_4_gram241_run32.bind (run row36647Orientation.signs 5 0x91546154854295613120)) = box36647_4_gram241_run40 := by decide +kernel

private theorem box36647_4_gram241_run : box36647_4_gram240_left.bind (run row36647Orientation.signs 45 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496927674658694a9649864956486547654) = box36647_4_gram241_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496927674658694a9649864956486547654 box36647_4_gram241_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496 box36647_4_gram241_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154 box36647_4_gram241_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251 box36647_4_gram241_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x91546154854295613120321082a6429686a5618492a1a9613120 box36647_4_gram241_run32_eq (box36647_4_gram241_run40_eq)))))

private def box36647_4_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram241_run40 0 0 5 6 (106655564436005) false).map Grid.toRows)
private def box36647_4_gram241_left : Option (Grid 11) := box36647_4_gram241_leftRows.map Grid.ofRows
private theorem box36647_4_gram241_left_eq : splitChild? row36647Orientation.signs box36647_4_gram241_run40 0 0 5 6 (106655564436005) false = box36647_4_gram241_left := by decide +kernel

private def box36647_4_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram241_run40 0 0 5 6 (106655564436005) true).map Grid.toRows)
private def box36647_4_gram241_right : Option (Grid 11) := box36647_4_gram241_rightRows.map Grid.ofRows
private theorem box36647_4_gram241_right_eq : splitChild? row36647Orientation.signs box36647_4_gram241_run40 0 0 5 6 (106655564436005) true = box36647_4_gram241_right := by decide +kernel

private def box36647_4_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_left.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5915493a1a791a9617195a1659564916461546152))).map Grid.toRows)
private def box36647_4_gram242_run0 : Option (Grid 11) := box36647_4_gram242_run0Rows.map Grid.ofRows
private theorem box36647_4_gram242_run0_eq : (box36647_4_gram241_left.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5915493a1a791a9617195a1659564916461546152)) = box36647_4_gram242_run0 := by decide +kernel

private def box36647_4_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram242_run0.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5915493a1))).map Grid.toRows)
private def box36647_4_gram242_run8 : Option (Grid 11) := box36647_4_gram242_run8Rows.map Grid.ofRows
private theorem box36647_4_gram242_run8_eq : (box36647_4_gram242_run0.bind (run row36647Orientation.signs 8 0x321032973197927676a572a5915493a1)) = box36647_4_gram242_run8 := by decide +kernel

private theorem box36647_4_gram242_run : box36647_4_gram241_left.bind (run row36647Orientation.signs 16 0x321032973197927676a572a5915493a1a791a9617195a1659564916461546152) = box36647_4_gram242_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x321032973197927676a572a5915493a1a791a9617195a1659564916461546152 box36647_4_gram242_run0_eq (box36647_4_gram242_run8_eq)

def box36647_4_gram242 : Tree 11 := .close 16 0x321032973197927676a572a5915493a1a791a9617195a1659564916461546152
private theorem box36647_4_gram242_checked : box36647_4_gram242.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram241_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram242_run (by decide +kernel)

private def box36647_4_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram241_right.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a1657165986491648654915461546152954292a1a961765131203210))).map Grid.toRows)
private def box36647_4_gram243_run0 : Option (Grid 11) := box36647_4_gram243_run0Rows.map Grid.ofRows
private theorem box36647_4_gram243_run0_eq : (box36647_4_gram241_right.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a1657165986491648654915461546152954292a1a961765131203210)) = box36647_4_gram243_run0 := by decide +kernel

private def box36647_4_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram243_run0.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a16571659864916486549154))).map Grid.toRows)
private def box36647_4_gram243_run8 : Option (Grid 11) := box36647_4_gram243_run8Rows.map Grid.ofRows
private theorem box36647_4_gram243_run8_eq : (box36647_4_gram243_run0.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a16571659864916486549154)) = box36647_4_gram243_run8 := by decide +kernel

private def box36647_4_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram243_run8.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a942969276))).map Grid.toRows)
private def box36647_4_gram243_run16 : Option (Grid 11) := box36647_4_gram243_run16Rows.map Grid.ofRows
private theorem box36647_4_gram243_run16_eq : (box36647_4_gram243_run8.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a942969276)) = box36647_4_gram243_run16 := by decide +kernel

private def box36647_4_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram243_run16.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a1))).map Grid.toRows)
private def box36647_4_gram243_run24 : Option (Grid 11) := box36647_4_gram243_run24Rows.map Grid.ofRows
private theorem box36647_4_gram243_run24_eq : (box36647_4_gram243_run16.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a571952165618492649154a7927692956293a1)) = box36647_4_gram243_run24 := by decide +kernel

private def box36647_4_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram243_run24.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a57195))).map Grid.toRows)
private def box36647_4_gram243_run32 : Option (Grid 11) := box36647_4_gram243_run32Rows.map Grid.ofRows
private theorem box36647_4_gram243_run32_eq : (box36647_4_gram243_run24.bind (run row36647Orientation.signs 8 0x54212130329731974296927676a572a57195)) = box36647_4_gram243_run32 := by decide +kernel

private def box36647_4_gram243_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram243_run32.bind (run row36647Orientation.signs 1 0x5421))).map Grid.toRows)
private def box36647_4_gram243_run40 : Option (Grid 11) := box36647_4_gram243_run40Rows.map Grid.ofRows
private theorem box36647_4_gram243_run40_eq : (box36647_4_gram243_run32.bind (run row36647Orientation.signs 1 0x5421)) = box36647_4_gram243_run40 := by decide +kernel

private theorem box36647_4_gram243_run : box36647_4_gram241_right.bind (run row36647Orientation.signs 41 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a1657165986491648654915461546152954292a1a961765131203210) = box36647_4_gram243_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a1657165986491648654915461546152954292a1a961765131203210 box36647_4_gram243_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a16571659864916486549154 box36647_4_gram243_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a942969276 box36647_4_gram243_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x54212130329731974296927676a572a571952165618492649154a7927692956293a1 box36647_4_gram243_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x54212130329731974296927676a572a57195 box36647_4_gram243_run32_eq (box36647_4_gram243_run40_eq)))))

def box36647_4_gram243 : Tree 11 := .close 41 0x54212130329731974296927676a572a571952165618492649154a7927692956293a192a1a7918691a961956181a94296927686a5a265a1657165986491648654915461546152954292a1a961765131203210
private theorem box36647_4_gram243_checked : box36647_4_gram243.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram241_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram243_run (by decide +kernel)

def box36647_4_gram241 : Tree 11 := .split 45 0x91546154854295613120321082a6429686a5618492a1a961312081a985a686a5215461528542a9614251854181a921a96184a964986491547154a4526152425181a921a982a642a6a496927674658694a9649864956486547654 5 6 (106655564436005) box36647_4_gram242 box36647_4_gram243
private theorem box36647_4_gram241_checked : box36647_4_gram241.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram240_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram241_run box36647_4_gram241_left_eq box36647_4_gram241_right_eq box36647_4_gram242_checked box36647_4_gram243_checked

private def box36647_4_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram240_right.bind (run row36647Orientation.signs 8 0x654242512154425121a942a6a465a964))).map Grid.toRows)
private def box36647_4_gram244_run0 : Option (Grid 11) := box36647_4_gram244_run0Rows.map Grid.ofRows
private theorem box36647_4_gram244_run0_eq : (box36647_4_gram240_right.bind (run row36647Orientation.signs 8 0x654242512154425121a942a6a465a964)) = box36647_4_gram244_run0 := by decide +kernel

private theorem box36647_4_gram244_run : box36647_4_gram240_right.bind (run row36647Orientation.signs 8 0x654242512154425121a942a6a465a964) = box36647_4_gram244_run0 :=
  box36647_4_gram244_run0_eq

def box36647_4_gram244 : Tree 11 := .close 8 0x654242512154425121a942a6a465a964
private theorem box36647_4_gram244_checked : box36647_4_gram244.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram240_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram244_run (by decide +kernel)

def box36647_4_gram240 : Tree 11 := .split 3 0x9154a4659564 4 6 (-183551131428282) box36647_4_gram241 box36647_4_gram244
private theorem box36647_4_gram240_checked : box36647_4_gram240.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram234_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram240_run box36647_4_gram240_left_eq box36647_4_gram240_right_eq box36647_4_gram241_checked box36647_4_gram244_checked

def box36647_4_gram234 : Tree 11 := .split 2 0x42a6a265 4 5 (81023708771912) box36647_4_gram235 box36647_4_gram240
private theorem box36647_4_gram234_checked : box36647_4_gram234.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram233_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram234_run box36647_4_gram234_left_eq box36647_4_gram234_right_eq box36647_4_gram235_checked box36647_4_gram240_checked

private def box36647_4_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram233_right.bind (run row36647Orientation.signs 8 0x21a9429692a1a964a452425121a9429692a1a96491549276a26595647652))).map Grid.toRows)
private def box36647_4_gram245_run0 : Option (Grid 11) := box36647_4_gram245_run0Rows.map Grid.ofRows
private theorem box36647_4_gram245_run0_eq : (box36647_4_gram233_right.bind (run row36647Orientation.signs 8 0x21a9429692a1a964a452425121a9429692a1a96491549276a26595647652)) = box36647_4_gram245_run0 := by decide +kernel

private def box36647_4_gram245_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram245_run0.bind (run row36647Orientation.signs 7 0x21a9429692a1a964a452425121a9))).map Grid.toRows)
private def box36647_4_gram245_run8 : Option (Grid 11) := box36647_4_gram245_run8Rows.map Grid.ofRows
private theorem box36647_4_gram245_run8_eq : (box36647_4_gram245_run0.bind (run row36647Orientation.signs 7 0x21a9429692a1a964a452425121a9)) = box36647_4_gram245_run8 := by decide +kernel

private theorem box36647_4_gram245_run : box36647_4_gram233_right.bind (run row36647Orientation.signs 15 0x21a9429692a1a964a452425121a9429692a1a96491549276a26595647652) = box36647_4_gram245_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x21a9429692a1a964a452425121a9429692a1a96491549276a26595647652 box36647_4_gram245_run0_eq (box36647_4_gram245_run8_eq)

private def box36647_4_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram245_run8 0 0 4 5 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram245_left : Option (Grid 11) := box36647_4_gram245_leftRows.map Grid.ofRows
private theorem box36647_4_gram245_left_eq : splitChild? row36647Orientation.signs box36647_4_gram245_run8 0 0 4 5 (81023708771912) false = box36647_4_gram245_left := by decide +kernel

private def box36647_4_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram245_run8 0 0 4 5 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram245_right : Option (Grid 11) := box36647_4_gram245_rightRows.map Grid.ofRows
private theorem box36647_4_gram245_right_eq : splitChild? row36647Orientation.signs box36647_4_gram245_run8 0 0 4 5 (81023708771912) true = box36647_4_gram245_right := by decide +kernel

private def box36647_4_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram245_left.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251))).map Grid.toRows)
private def box36647_4_gram246_run0 : Option (Grid 11) := box36647_4_gram246_run0Rows.map Grid.ofRows
private theorem box36647_4_gram246_run0_eq : (box36647_4_gram245_left.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251)) = box36647_4_gram246_run0 := by decide +kernel

private def box36647_4_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a9614251))).map Grid.toRows)
private def box36647_4_gram246_run8 : Option (Grid 11) := box36647_4_gram246_run8Rows.map Grid.ofRows
private theorem box36647_4_gram246_run8_eq : (box36647_4_gram246_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a9614251)) = box36647_4_gram246_run8 := by decide +kernel

private def box36647_4_gram246_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a96142513120))).map Grid.toRows)
private def box36647_4_gram246_run16 : Option (Grid 11) := box36647_4_gram246_run16Rows.map Grid.ofRows
private theorem box36647_4_gram246_run16_eq : (box36647_4_gram246_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a96142513120)) = box36647_4_gram246_run16 := by decide +kernel

private def box36647_4_gram246_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296))).map Grid.toRows)
private def box36647_4_gram246_run24 : Option (Grid 11) := box36647_4_gram246_run24Rows.map Grid.ofRows
private theorem box36647_4_gram246_run24_eq : (box36647_4_gram246_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296)) = box36647_4_gram246_run24 := by decide +kernel

private def box36647_4_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154))).map Grid.toRows)
private def box36647_4_gram246_run32 : Option (Grid 11) := box36647_4_gram246_run32Rows.map Grid.ofRows
private theorem box36647_4_gram246_run32_eq : (box36647_4_gram246_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154)) = box36647_4_gram246_run32 := by decide +kernel

private def box36647_4_gram246_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run32.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a961))).map Grid.toRows)
private def box36647_4_gram246_run40 : Option (Grid 11) := box36647_4_gram246_run40Rows.map Grid.ofRows
private theorem box36647_4_gram246_run40_eq : (box36647_4_gram246_run32.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a961)) = box36647_4_gram246_run40 := by decide +kernel

private def box36647_4_gram246_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run40.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a9614051502131203210))).map Grid.toRows)
private def box36647_4_gram246_run48 : Option (Grid 11) := box36647_4_gram246_run48Rows.map Grid.ofRows
private theorem box36647_4_gram246_run48_eq : (box36647_4_gram246_run40.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a9614051502131203210)) = box36647_4_gram246_run48 := by decide +kernel

private def box36647_4_gram246_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run48.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842))).map Grid.toRows)
private def box36647_4_gram246_run56 : Option (Grid 11) := box36647_4_gram246_run56Rows.map Grid.ofRows
private theorem box36647_4_gram246_run56_eq : (box36647_4_gram246_run48.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842)) = box36647_4_gram246_run56 := by decide +kernel

private def box36647_4_gram246_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run56.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a0213210))).map Grid.toRows)
private def box36647_4_gram246_run64 : Option (Grid 11) := box36647_4_gram246_run64Rows.map Grid.ofRows
private theorem box36647_4_gram246_run64_eq : (box36647_4_gram246_run56.bind (run row36647Orientation.signs 8 0xa120a2102154a083a34243a88054a452a34240518041a0213210)) = box36647_4_gram246_run64 := by decide +kernel

private def box36647_4_gram246_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram246_run64.bind (run row36647Orientation.signs 5 0xa120a2102154a083a342))).map Grid.toRows)
private def box36647_4_gram246_run72 : Option (Grid 11) := box36647_4_gram246_run72Rows.map Grid.ofRows
private theorem box36647_4_gram246_run72_eq : (box36647_4_gram246_run64.bind (run row36647Orientation.signs 5 0xa120a2102154a083a342)) = box36647_4_gram246_run72 := by decide +kernel

private theorem box36647_4_gram246_run : box36647_4_gram245_left.bind (run row36647Orientation.signs 77 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251) = box36647_4_gram246_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251 box36647_4_gram246_run0_eq (run_from_eq row36647Orientation.signs 8 61 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a9614251 box36647_4_gram246_run8_eq (run_from_eq row36647Orientation.signs 8 53 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a96142513120 box36647_4_gram246_run16_eq (run_from_eq row36647Orientation.signs 8 45 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296 box36647_4_gram246_run24_eq (run_from_eq row36647Orientation.signs 8 37 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154 box36647_4_gram246_run32_eq (run_from_eq row36647Orientation.signs 8 29 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a961 box36647_4_gram246_run40_eq (run_from_eq row36647Orientation.signs 8 21 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a9614051502131203210 box36647_4_gram246_run48_eq (run_from_eq row36647Orientation.signs 8 13 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842 box36647_4_gram246_run56_eq (run_from_eq row36647Orientation.signs 8 5 0xa120a2102154a083a34243a88054a452a34240518041a0213210 box36647_4_gram246_run64_eq (box36647_4_gram246_run72_eq)))))))))

def box36647_4_gram246 : Tree 11 := .close 77 0xa120a2102154a083a34243a88054a452a34240518041a021321085a981a943a84296a492a39295629842504293a192a1a96140515021312032108254915421549562a452615292a1a96185413120321082a981a982a642969154215495626152a05292a1a96150214296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251
private theorem box36647_4_gram246_checked : box36647_4_gram246.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram245_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram246_run (by decide +kernel)

private def box36647_4_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram245_right.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a921a9a9649864956486549154a4524251))).map Grid.toRows)
private def box36647_4_gram247_run0 : Option (Grid 11) := box36647_4_gram247_run0Rows.map Grid.ofRows
private theorem box36647_4_gram247_run0_eq : (box36647_4_gram245_right.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a921a9a9649864956486549154a4524251)) = box36647_4_gram247_run0 := by decide +kernel

private def box36647_4_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run0.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a9))).map Grid.toRows)
private def box36647_4_gram247_run8 : Option (Grid 11) := box36647_4_gram247_run8Rows.map Grid.ofRows
private theorem box36647_4_gram247_run8_eq : (box36647_4_gram247_run0.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a9)) = box36647_4_gram247_run8 := by decide +kernel

private def box36647_4_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run8.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a4))).map Grid.toRows)
private def box36647_4_gram247_run16 : Option (Grid 11) := box36647_4_gram247_run16Rows.map Grid.ofRows
private theorem box36647_4_gram247_run16_eq : (box36647_4_gram247_run8.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a4)) = box36647_4_gram247_run16 := by decide +kernel

private def box36647_4_gram247_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run16.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295628542))).map Grid.toRows)
private def box36647_4_gram247_run24 : Option (Grid 11) := box36647_4_gram247_run24Rows.map Grid.ofRows
private theorem box36647_4_gram247_run24_eq : (box36647_4_gram247_run16.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295628542)) = box36647_4_gram247_run24 := by decide +kernel

private def box36647_4_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run24.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a5))).map Grid.toRows)
private def box36647_4_gram247_run32 : Option (Grid 11) := box36647_4_gram247_run32Rows.map Grid.ofRows
private theorem box36647_4_gram247_run32_eq : (box36647_4_gram247_run24.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a5)) = box36647_4_gram247_run32 := by decide +kernel

private def box36647_4_gram247_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run32.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a1))).map Grid.toRows)
private def box36647_4_gram247_run40 : Option (Grid 11) := box36647_4_gram247_run40Rows.map Grid.ofRows
private theorem box36647_4_gram247_run40_eq : (box36647_4_gram247_run32.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a1)) = box36647_4_gram247_run40 := by decide +kernel

private def box36647_4_gram247_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run40.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692))).map Grid.toRows)
private def box36647_4_gram247_run48 : Option (Grid 11) := box36647_4_gram247_run48Rows.map Grid.ofRows
private theorem box36647_4_gram247_run48_eq : (box36647_4_gram247_run40.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692)) = box36647_4_gram247_run48 := by decide +kernel

private def box36647_4_gram247_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run48.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a642969276))).map Grid.toRows)
private def box36647_4_gram247_run56 : Option (Grid 11) := box36647_4_gram247_run56Rows.map Grid.ofRows
private theorem box36647_4_gram247_run56_eq : (box36647_4_gram247_run48.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a642969276)) = box36647_4_gram247_run56 := by decide +kernel

private def box36647_4_gram247_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run56.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a1))).map Grid.toRows)
private def box36647_4_gram247_run64 : Option (Grid 11) := box36647_4_gram247_run64Rows.map Grid.ofRows
private theorem box36647_4_gram247_run64_eq : (box36647_4_gram247_run56.bind (run row36647Orientation.signs 8 0x312032103176719532a46384618491542154438263729562a452954292a1)) = box36647_4_gram247_run64 := by decide +kernel

private def box36647_4_gram247_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram247_run64.bind (run row36647Orientation.signs 7 0x312032103176719532a463846184))).map Grid.toRows)
private def box36647_4_gram247_run72 : Option (Grid 11) := box36647_4_gram247_run72Rows.map Grid.ofRows
private theorem box36647_4_gram247_run72_eq : (box36647_4_gram247_run64.bind (run row36647Orientation.signs 7 0x312032103176719532a463846184)) = box36647_4_gram247_run72 := by decide +kernel

private theorem box36647_4_gram247_run : box36647_4_gram245_right.bind (run row36647Orientation.signs 79 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a921a9a9649864956486549154a4524251) = box36647_4_gram247_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a921a9a9649864956486549154a4524251 box36647_4_gram247_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a9 box36647_4_gram247_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a4 box36647_4_gram247_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a561848654825491542154769295628542 box36647_4_gram247_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a5 box36647_4_gram247_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a1 box36647_4_gram247_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692 box36647_4_gram247_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a642969276 box36647_4_gram247_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x312032103176719532a46384618491542154438263729562a452954292a1 box36647_4_gram247_run64_eq (box36647_4_gram247_run72_eq)))))))))

def box36647_4_gram247 : Tree 11 := .close 79 0x312032103176719532a46384618491542154438263729562a452954292a186917691a961321043a882a64296927686a57195716561849264915481547692a492a3929562615298429542854293a192a1a9613120321082a64296927686a56184865482549154215476929562854292a1a9618541312081a982a6429692a46184a96491542154a4526152425181a921a9a9649864956486549154a4524251
private theorem box36647_4_gram247_checked : box36647_4_gram247.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram245_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram247_run (by decide +kernel)

def box36647_4_gram245 : Tree 11 := .split 15 0x21a9429692a1a964a452425121a9429692a1a96491549276a26595647652 4 5 (81023708771912) box36647_4_gram246 box36647_4_gram247
private theorem box36647_4_gram245_checked : box36647_4_gram245.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram233_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram245_run box36647_4_gram245_left_eq box36647_4_gram245_right_eq box36647_4_gram246_checked box36647_4_gram247_checked

def box36647_4_gram233 : Tree 11 := .split 3 0xa49698648654 5 6 (119471492268051) box36647_4_gram234 box36647_4_gram245
private theorem box36647_4_gram233_checked : box36647_4_gram233.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram232_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram233_run box36647_4_gram233_left_eq box36647_4_gram233_right_eq box36647_4_gram234_checked box36647_4_gram245_checked

private theorem box36647_4_gram248_run : box36647_4_gram232_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram232_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram232_right

private def box36647_4_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram232_right 0 0 5 6 (119471492268051) false).map Grid.toRows)
private def box36647_4_gram248_left : Option (Grid 11) := box36647_4_gram248_leftRows.map Grid.ofRows
private theorem box36647_4_gram248_left_eq : splitChild? row36647Orientation.signs box36647_4_gram232_right 0 0 5 6 (119471492268051) false = box36647_4_gram248_left := by decide +kernel

private def box36647_4_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram232_right 0 0 5 6 (119471492268051) true).map Grid.toRows)
private def box36647_4_gram248_right : Option (Grid 11) := box36647_4_gram248_rightRows.map Grid.ofRows
private theorem box36647_4_gram248_right_eq : splitChild? row36647Orientation.signs box36647_4_gram232_right 0 0 5 6 (119471492268051) true = box36647_4_gram248_right := by decide +kernel

private def box36647_4_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram248_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_4_gram249_run0 : Option (Grid 11) := box36647_4_gram249_run0Rows.map Grid.ofRows
private theorem box36647_4_gram249_run0_eq : (box36647_4_gram248_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_4_gram249_run0 := by decide +kernel

private def box36647_4_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram249_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_4_gram249_run8 : Option (Grid 11) := box36647_4_gram249_run8Rows.map Grid.ofRows
private theorem box36647_4_gram249_run8_eq : (box36647_4_gram249_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_4_gram249_run8 := by decide +kernel

private theorem box36647_4_gram249_run : box36647_4_gram248_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_4_gram249_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_4_gram249_run0_eq (box36647_4_gram249_run8_eq)

def box36647_4_gram249 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_4_gram249_checked : box36647_4_gram249.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram248_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram249_run (by decide +kernel)

private def box36647_4_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram248_right.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_4_gram250_run0 : Option (Grid 11) := box36647_4_gram250_run0Rows.map Grid.ofRows
private theorem box36647_4_gram250_run0_eq : (box36647_4_gram248_right.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652)) = box36647_4_gram250_run0 := by decide +kernel

private def box36647_4_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram250_run0.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a452))).map Grid.toRows)
private def box36647_4_gram250_run8 : Option (Grid 11) := box36647_4_gram250_run8Rows.map Grid.ofRows
private theorem box36647_4_gram250_run8_eq : (box36647_4_gram250_run0.bind (run row36647Orientation.signs 8 0x429692a1a964a452429692a1a964a452429692a1a9649154a452)) = box36647_4_gram250_run8 := by decide +kernel

private def box36647_4_gram250_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram250_run8.bind (run row36647Orientation.signs 5 0x429692a1a964a4524296))).map Grid.toRows)
private def box36647_4_gram250_run16 : Option (Grid 11) := box36647_4_gram250_run16Rows.map Grid.ofRows
private theorem box36647_4_gram250_run16_eq : (box36647_4_gram250_run8.bind (run row36647Orientation.signs 5 0x429692a1a964a4524296)) = box36647_4_gram250_run16 := by decide +kernel

private theorem box36647_4_gram250_run : box36647_4_gram248_right.bind (run row36647Orientation.signs 21 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652) = box36647_4_gram250_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652 box36647_4_gram250_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x429692a1a964a452429692a1a964a452429692a1a9649154a452 box36647_4_gram250_run8_eq (box36647_4_gram250_run16_eq))

private def box36647_4_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram250_run16 0 0 4 5 (81023708771912) false).map Grid.toRows)
private def box36647_4_gram250_left : Option (Grid 11) := box36647_4_gram250_leftRows.map Grid.ofRows
private theorem box36647_4_gram250_left_eq : splitChild? row36647Orientation.signs box36647_4_gram250_run16 0 0 4 5 (81023708771912) false = box36647_4_gram250_left := by decide +kernel

private def box36647_4_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram250_run16 0 0 4 5 (81023708771912) true).map Grid.toRows)
private def box36647_4_gram250_right : Option (Grid 11) := box36647_4_gram250_rightRows.map Grid.ofRows
private theorem box36647_4_gram250_right_eq : splitChild? row36647Orientation.signs box36647_4_gram250_run16 0 0 4 5 (81023708771912) true = box36647_4_gram250_right := by decide +kernel

private def box36647_4_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram250_left.bind (run row36647Orientation.signs 7 0x6542425121a4a462a45242654251))).map Grid.toRows)
private def box36647_4_gram251_run0 : Option (Grid 11) := box36647_4_gram251_run0Rows.map Grid.ofRows
private theorem box36647_4_gram251_run0_eq : (box36647_4_gram250_left.bind (run row36647Orientation.signs 7 0x6542425121a4a462a45242654251)) = box36647_4_gram251_run0 := by decide +kernel

private theorem box36647_4_gram251_run : box36647_4_gram250_left.bind (run row36647Orientation.signs 7 0x6542425121a4a462a45242654251) = box36647_4_gram251_run0 :=
  box36647_4_gram251_run0_eq

def box36647_4_gram251 : Tree 11 := .close 7 0x6542425121a4a462a45242654251
private theorem box36647_4_gram251_checked : box36647_4_gram251.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram250_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram251_run (by decide +kernel)

private def box36647_4_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram250_right.bind (run row36647Orientation.signs 8 0x62545462645265424251429692a42154a462a452a961425121a96194a9649154a4524251))).map Grid.toRows)
private def box36647_4_gram252_run0 : Option (Grid 11) := box36647_4_gram252_run0Rows.map Grid.ofRows
private theorem box36647_4_gram252_run0_eq : (box36647_4_gram250_right.bind (run row36647Orientation.signs 8 0x62545462645265424251429692a42154a462a452a961425121a96194a9649154a4524251)) = box36647_4_gram252_run0 := by decide +kernel

private def box36647_4_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram252_run0.bind (run row36647Orientation.signs 8 0x62545462645265424251429692a42154a462a452))).map Grid.toRows)
private def box36647_4_gram252_run8 : Option (Grid 11) := box36647_4_gram252_run8Rows.map Grid.ofRows
private theorem box36647_4_gram252_run8_eq : (box36647_4_gram252_run0.bind (run row36647Orientation.signs 8 0x62545462645265424251429692a42154a462a452)) = box36647_4_gram252_run8 := by decide +kernel

private def box36647_4_gram252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram252_run8.bind (run row36647Orientation.signs 2 0x62545462))).map Grid.toRows)
private def box36647_4_gram252_run16 : Option (Grid 11) := box36647_4_gram252_run16Rows.map Grid.ofRows
private theorem box36647_4_gram252_run16_eq : (box36647_4_gram252_run8.bind (run row36647Orientation.signs 2 0x62545462)) = box36647_4_gram252_run16 := by decide +kernel

private theorem box36647_4_gram252_run : box36647_4_gram250_right.bind (run row36647Orientation.signs 18 0x62545462645265424251429692a42154a462a452a961425121a96194a9649154a4524251) = box36647_4_gram252_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x62545462645265424251429692a42154a462a452a961425121a96194a9649154a4524251 box36647_4_gram252_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x62545462645265424251429692a42154a462a452 box36647_4_gram252_run8_eq (box36647_4_gram252_run16_eq))

def box36647_4_gram252 : Tree 11 := .close 18 0x62545462645265424251429692a42154a462a452a961425121a96194a9649154a4524251
private theorem box36647_4_gram252_checked : box36647_4_gram252.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram250_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram252_run (by decide +kernel)

def box36647_4_gram250 : Tree 11 := .split 21 0x429692a1a964a452429692a1a964a452429692a1a9649154a4526152425142a6927621a5a26595647652 4 5 (81023708771912) box36647_4_gram251 box36647_4_gram252
private theorem box36647_4_gram250_checked : box36647_4_gram250.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram248_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram250_run box36647_4_gram250_left_eq box36647_4_gram250_right_eq box36647_4_gram251_checked box36647_4_gram252_checked

def box36647_4_gram248 : Tree 11 := .split 0 0x0 5 6 (119471492268051) box36647_4_gram249 box36647_4_gram250
private theorem box36647_4_gram248_checked : box36647_4_gram248.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram232_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram248_run box36647_4_gram248_left_eq box36647_4_gram248_right_eq box36647_4_gram249_checked box36647_4_gram250_checked

def box36647_4_gram232 : Tree 11 := .split 0 0x0 4 6 (-170735203596236) box36647_4_gram233 box36647_4_gram248
theorem box36647_4_gram232_checked : box36647_4_gram232.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram210_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram232_run box36647_4_gram232_left_eq box36647_4_gram232_right_eq box36647_4_gram233_checked box36647_4_gram248_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
