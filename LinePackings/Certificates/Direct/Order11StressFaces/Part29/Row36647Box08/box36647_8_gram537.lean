module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_8_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram531_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_8_gram537_run0 : Option (Grid 11) := box36647_8_gram537_run0Rows.map Grid.ofRows
private theorem box36647_8_gram537_run0_eq : (box36647_8_gram531_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_8_gram537_run0 := by decide +kernel

private theorem box36647_8_gram537_run : box36647_8_gram531_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_8_gram537_run0 :=
  box36647_8_gram537_run0_eq

private def box36647_8_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram537_run0 0 0 4 5 (172840822932959) false).map Grid.toRows)
private def box36647_8_gram537_left : Option (Grid 11) := box36647_8_gram537_leftRows.map Grid.ofRows
private theorem box36647_8_gram537_left_eq : splitChild? row36647Orientation.signs box36647_8_gram537_run0 0 0 4 5 (172840822932959) false = box36647_8_gram537_left := by decide +kernel

private def box36647_8_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram537_run0 0 0 4 5 (172840822932959) true).map Grid.toRows)
private def box36647_8_gram537_right : Option (Grid 11) := box36647_8_gram537_rightRows.map Grid.ofRows
private theorem box36647_8_gram537_right_eq : splitChild? row36647Orientation.signs box36647_8_gram537_run0 0 0 4 5 (172840822932959) true = box36647_8_gram537_right := by decide +kernel

private def box36647_8_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram537_left.bind (run row36647Orientation.signs 6 0x215074515041715474514051))).map Grid.toRows)
private def box36647_8_gram538_run0 : Option (Grid 11) := box36647_8_gram538_run0Rows.map Grid.ofRows
private theorem box36647_8_gram538_run0_eq : (box36647_8_gram537_left.bind (run row36647Orientation.signs 6 0x215074515041715474514051)) = box36647_8_gram538_run0 := by decide +kernel

private theorem box36647_8_gram538_run : box36647_8_gram537_left.bind (run row36647Orientation.signs 6 0x215074515041715474514051) = box36647_8_gram538_run0 :=
  box36647_8_gram538_run0_eq

private def box36647_8_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram538_run0 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram538_left : Option (Grid 11) := box36647_8_gram538_leftRows.map Grid.ofRows
private theorem box36647_8_gram538_left_eq : splitChild? row36647Orientation.signs box36647_8_gram538_run0 0 0 4 6 (-172840822932960) false = box36647_8_gram538_left := by decide +kernel

private def box36647_8_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram538_run0 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram538_right : Option (Grid 11) := box36647_8_gram538_rightRows.map Grid.ofRows
private theorem box36647_8_gram538_right_eq : splitChild? row36647Orientation.signs box36647_8_gram538_run0 0 0 4 6 (-172840822932960) true = box36647_8_gram538_right := by decide +kernel

private def box36647_8_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram538_left.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184615281a991a4a964a496769498648654))).map Grid.toRows)
private def box36647_8_gram539_run0 : Option (Grid 11) := box36647_8_gram539_run0Rows.map Grid.ofRows
private theorem box36647_8_gram539_run0_eq : (box36647_8_gram538_left.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184615281a991a4a964a496769498648654)) = box36647_8_gram539_run0 := by decide +kernel

private def box36647_8_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run0.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184))).map Grid.toRows)
private def box36647_8_gram539_run8 : Option (Grid 11) := box36647_8_gram539_run8Rows.map Grid.ofRows
private theorem box36647_8_gram539_run8_eq : (box36647_8_gram539_run0.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184)) = box36647_8_gram539_run8 := by decide +kernel

private def box36647_8_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run8.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a7917691745174967154769174967154))).map Grid.toRows)
private def box36647_8_gram539_run16 : Option (Grid 11) := box36647_8_gram539_run16Rows.map Grid.ofRows
private theorem box36647_8_gram539_run16_eq : (box36647_8_gram539_run8.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a7917691745174967154769174967154)) = box36647_8_gram539_run16 := by decide +kernel

private def box36647_8_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run16.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154))).map Grid.toRows)
private def box36647_8_gram539_run24 : Option (Grid 11) := box36647_8_gram539_run24Rows.map Grid.ofRows
private theorem box36647_8_gram539_run24_eq : (box36647_8_gram539_run16.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154)) = box36647_8_gram539_run24 := by decide +kernel

private def box36647_8_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run24.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496))).map Grid.toRows)
private def box36647_8_gram539_run32 : Option (Grid 11) := box36647_8_gram539_run32Rows.map Grid.ofRows
private theorem box36647_8_gram539_run32_eq : (box36647_8_gram539_run24.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496)) = box36647_8_gram539_run32 := by decide +kernel

private def box36647_8_gram539_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run32.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a471547691))).map Grid.toRows)
private def box36647_8_gram539_run40 : Option (Grid 11) := box36647_8_gram539_run40Rows.map Grid.ofRows
private theorem box36647_8_gram539_run40_eq : (box36647_8_gram539_run32.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a47154769174517496a47591a471547691)) = box36647_8_gram539_run40 := by decide +kernel

private def box36647_8_gram539_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run40.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a4))).map Grid.toRows)
private def box36647_8_gram539_run48 : Option (Grid 11) := box36647_8_gram539_run48Rows.map Grid.ofRows
private theorem box36647_8_gram539_run48_eq : (box36647_8_gram539_run40.bind (run row36647Orientation.signs 8 0x7496a47591a47154769174517496a47591a4)) = box36647_8_gram539_run48 := by decide +kernel

private def box36647_8_gram539_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_run48.bind (run row36647Orientation.signs 1 0x7496))).map Grid.toRows)
private def box36647_8_gram539_run56 : Option (Grid 11) := box36647_8_gram539_run56Rows.map Grid.ofRows
private theorem box36647_8_gram539_run56_eq : (box36647_8_gram539_run48.bind (run row36647Orientation.signs 1 0x7496)) = box36647_8_gram539_run56 := by decide +kernel

private theorem box36647_8_gram539_run : box36647_8_gram538_left.bind (run row36647Orientation.signs 57 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184615281a991a4a964a496769498648654) = box36647_8_gram539_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184615281a991a4a964a496769498648654 box36647_8_gram539_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184 box36647_8_gram539_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a7917691745174967154769174967154 box36647_8_gram539_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154 box36647_8_gram539_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496 box36647_8_gram539_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x7496a47591a47154769174517496a47591a47154769174517496a47591a471547691 box36647_8_gram539_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x7496a47591a47154769174517496a47591a4 box36647_8_gram539_run48_eq (box36647_8_gram539_run56_eq)))))))

private def box36647_8_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram539_run56 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram539_left : Option (Grid 11) := box36647_8_gram539_leftRows.map Grid.ofRows
private theorem box36647_8_gram539_left_eq : splitChild? row36647Orientation.signs box36647_8_gram539_run56 0 0 5 6 (71858036567557) false = box36647_8_gram539_left := by decide +kernel

private def box36647_8_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram539_run56 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram539_right : Option (Grid 11) := box36647_8_gram539_rightRows.map Grid.ofRows
private theorem box36647_8_gram539_right_eq : splitChild? row36647Orientation.signs box36647_8_gram539_run56 0 0 5 6 (71858036567557) true = box36647_8_gram539_right := by decide +kernel

private def box36647_8_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_left.bind (run row36647Orientation.signs 8 0x42a67496769181a971657691a9614251a26521656152))).map Grid.toRows)
private def box36647_8_gram540_run0 : Option (Grid 11) := box36647_8_gram540_run0Rows.map Grid.ofRows
private theorem box36647_8_gram540_run0_eq : (box36647_8_gram539_left.bind (run row36647Orientation.signs 8 0x42a67496769181a971657691a9614251a26521656152)) = box36647_8_gram540_run0 := by decide +kernel

private def box36647_8_gram540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram540_run0.bind (run row36647Orientation.signs 3 0x42a674967691))).map Grid.toRows)
private def box36647_8_gram540_run8 : Option (Grid 11) := box36647_8_gram540_run8Rows.map Grid.ofRows
private theorem box36647_8_gram540_run8_eq : (box36647_8_gram540_run0.bind (run row36647Orientation.signs 3 0x42a674967691)) = box36647_8_gram540_run8 := by decide +kernel

private theorem box36647_8_gram540_run : box36647_8_gram539_left.bind (run row36647Orientation.signs 11 0x42a67496769181a971657691a9614251a26521656152) = box36647_8_gram540_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x42a67496769181a971657691a9614251a26521656152 box36647_8_gram540_run0_eq (box36647_8_gram540_run8_eq)

private def box36647_8_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram540_run8 0 0 4 5 (160217974637284) false).map Grid.toRows)
private def box36647_8_gram540_left : Option (Grid 11) := box36647_8_gram540_leftRows.map Grid.ofRows
private theorem box36647_8_gram540_left_eq : splitChild? row36647Orientation.signs box36647_8_gram540_run8 0 0 4 5 (160217974637284) false = box36647_8_gram540_left := by decide +kernel

private def box36647_8_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram540_run8 0 0 4 5 (160217974637284) true).map Grid.toRows)
private def box36647_8_gram540_right : Option (Grid 11) := box36647_8_gram540_rightRows.map Grid.ofRows
private theorem box36647_8_gram540_right_eq : splitChild? row36647Orientation.signs box36647_8_gram540_run8 0 0 4 5 (160217974637284) true = box36647_8_gram540_right := by decide +kernel

private def box36647_8_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram540_left.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a692a682a686548254a05295a174514251))).map Grid.toRows)
private def box36647_8_gram541_run0 : Option (Grid 11) := box36647_8_gram541_run0Rows.map Grid.ofRows
private theorem box36647_8_gram541_run0_eq : (box36647_8_gram540_left.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a692a682a686548254a05295a174514251)) = box36647_8_gram541_run0 := by decide +kernel

private def box36647_8_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_run0.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a6))).map Grid.toRows)
private def box36647_8_gram541_run8 : Option (Grid 11) := box36647_8_gram541_run8Rows.map Grid.ofRows
private theorem box36647_8_gram541_run8_eq : (box36647_8_gram541_run0.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a6)) = box36647_8_gram541_run8 := by decide +kernel

private def box36647_8_gram541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_run8.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a1))).map Grid.toRows)
private def box36647_8_gram541_run16 : Option (Grid 11) := box36647_8_gram541_run16Rows.map Grid.ofRows
private theorem box36647_8_gram541_run16_eq : (box36647_8_gram541_run8.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a1)) = box36647_8_gram541_run16 := by decide +kernel

private def box36647_8_gram541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_run16.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154))).map Grid.toRows)
private def box36647_8_gram541_run24 : Option (Grid 11) := box36647_8_gram541_run24Rows.map Grid.ofRows
private theorem box36647_8_gram541_run24_eq : (box36647_8_gram541_run16.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154)) = box36647_8_gram541_run24 := by decide +kernel

private def box36647_8_gram541_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_run24.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a1))).map Grid.toRows)
private def box36647_8_gram541_run32 : Option (Grid 11) := box36647_8_gram541_run32Rows.map Grid.ofRows
private theorem box36647_8_gram541_run32_eq : (box36647_8_gram541_run24.bind (run row36647Orientation.signs 8 0x71547496915495a1769174519154715495a1)) = box36647_8_gram541_run32 := by decide +kernel

private def box36647_8_gram541_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_run32.bind (run row36647Orientation.signs 1 0x7154))).map Grid.toRows)
private def box36647_8_gram541_run40 : Option (Grid 11) := box36647_8_gram541_run40Rows.map Grid.ofRows
private theorem box36647_8_gram541_run40_eq : (box36647_8_gram541_run32.bind (run row36647Orientation.signs 1 0x7154)) = box36647_8_gram541_run40 := by decide +kernel

private theorem box36647_8_gram541_run : box36647_8_gram540_left.bind (run row36647Orientation.signs 41 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a692a682a686548254a05295a174514251) = box36647_8_gram541_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a692a682a686548254a05295a174514251 box36647_8_gram541_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a6 box36647_8_gram541_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a1 box36647_8_gram541_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154 box36647_8_gram541_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x71547496915495a1769174519154715495a1 box36647_8_gram541_run32_eq (box36647_8_gram541_run40_eq)))))

private def box36647_8_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram541_run40 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram541_left : Option (Grid 11) := box36647_8_gram541_leftRows.map Grid.ofRows
private theorem box36647_8_gram541_left_eq : splitChild? row36647Orientation.signs box36647_8_gram541_run40 0 0 4 6 (-185463671228635) false = box36647_8_gram541_left := by decide +kernel

private def box36647_8_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram541_run40 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram541_right : Option (Grid 11) := box36647_8_gram541_rightRows.map Grid.ofRows
private theorem box36647_8_gram541_right_eq : splitChild? row36647Orientation.signs box36647_8_gram541_run40 0 0 4 6 (-185463671228635) true = box36647_8_gram541_right := by decide +kernel

private def box36647_8_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_left.bind (run row36647Orientation.signs 8 0x742040a842a5a475708380738742a042804270424251405182a642a6a49674962165618486545042))).map Grid.toRows)
private def box36647_8_gram542_run0 : Option (Grid 11) := box36647_8_gram542_run0Rows.map Grid.ofRows
private theorem box36647_8_gram542_run0_eq : (box36647_8_gram541_left.bind (run row36647Orientation.signs 8 0x742040a842a5a475708380738742a042804270424251405182a642a6a49674962165618486545042)) = box36647_8_gram542_run0 := by decide +kernel

private def box36647_8_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram542_run0.bind (run row36647Orientation.signs 8 0x742040a842a5a475708380738742a0428042704242514051))).map Grid.toRows)
private def box36647_8_gram542_run8 : Option (Grid 11) := box36647_8_gram542_run8Rows.map Grid.ofRows
private theorem box36647_8_gram542_run8_eq : (box36647_8_gram542_run0.bind (run row36647Orientation.signs 8 0x742040a842a5a475708380738742a0428042704242514051)) = box36647_8_gram542_run8 := by decide +kernel

private def box36647_8_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram542_run8.bind (run row36647Orientation.signs 4 0x742040a842a5a475))).map Grid.toRows)
private def box36647_8_gram542_run16 : Option (Grid 11) := box36647_8_gram542_run16Rows.map Grid.ofRows
private theorem box36647_8_gram542_run16_eq : (box36647_8_gram542_run8.bind (run row36647Orientation.signs 4 0x742040a842a5a475)) = box36647_8_gram542_run16 := by decide +kernel

private theorem box36647_8_gram542_run : box36647_8_gram541_left.bind (run row36647Orientation.signs 20 0x742040a842a5a475708380738742a042804270424251405182a642a6a49674962165618486545042) = box36647_8_gram542_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x742040a842a5a475708380738742a042804270424251405182a642a6a49674962165618486545042 box36647_8_gram542_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x742040a842a5a475708380738742a0428042704242514051 box36647_8_gram542_run8_eq (box36647_8_gram542_run16_eq))

def box36647_8_gram542 : Tree 11 := .close 20 0x742040a842a5a475708380738742a042804270424251405182a642a6a49674962165618486545042
private theorem box36647_8_gram542_checked : box36647_8_gram542.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram541_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram542_run (by decide +kernel)

private def box36647_8_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram541_right.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a47571652165618498649154504295a17691a961))).map Grid.toRows)
private def box36647_8_gram543_run0 : Option (Grid 11) := box36647_8_gram543_run0Rows.map Grid.ofRows
private theorem box36647_8_gram543_run0_eq : (box36647_8_gram541_right.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a47571652165618498649154504295a17691a961)) = box36647_8_gram543_run0 := by decide +kernel

private def box36647_8_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram543_run0.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a4757165))).map Grid.toRows)
private def box36647_8_gram543_run8 : Option (Grid 11) := box36647_8_gram543_run8Rows.map Grid.ofRows
private theorem box36647_8_gram543_run8_eq : (box36647_8_gram543_run0.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a4757165)) = box36647_8_gram543_run8 := by decide +kernel

private def box36647_8_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram543_run8.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a96195617451))).map Grid.toRows)
private def box36647_8_gram543_run16 : Option (Grid 11) := box36647_8_gram543_run16Rows.map Grid.ofRows
private theorem box36647_8_gram543_run16_eq : (box36647_8_gram543_run8.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a96195617451)) = box36647_8_gram543_run16 := by decide +kernel

private def box36647_8_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram543_run16.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a084915470838073))).map Grid.toRows)
private def box36647_8_gram543_run24 : Option (Grid 11) := box36647_8_gram543_run24Rows.map Grid.ofRows
private theorem box36647_8_gram543_run24_eq : (box36647_8_gram543_run16.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a084915470838073)) = box36647_8_gram543_run24 := by decide +kernel

private def box36647_8_gram543_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram543_run24.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a67496))).map Grid.toRows)
private def box36647_8_gram543_run32 : Option (Grid 11) := box36647_8_gram543_run32Rows.map Grid.ofRows
private theorem box36647_8_gram543_run32_eq : (box36647_8_gram543_run24.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a67496)) = box36647_8_gram543_run32 := by decide +kernel

private def box36647_8_gram543_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram543_run32.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042))).map Grid.toRows)
private def box36647_8_gram543_run40 : Option (Grid 11) := box36647_8_gram543_run40Rows.map Grid.ofRows
private theorem box36647_8_gram543_run40_eq : (box36647_8_gram543_run32.bind (run row36647Orientation.signs 8 0x80a66085a0848073508260728742a0427042)) = box36647_8_gram543_run40 := by decide +kernel

private def box36647_8_gram543_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram543_run40.bind (run row36647Orientation.signs 1 0x80a6))).map Grid.toRows)
private def box36647_8_gram543_run48 : Option (Grid 11) := box36647_8_gram543_run48Rows.map Grid.ofRows
private theorem box36647_8_gram543_run48_eq : (box36647_8_gram543_run40.bind (run row36647Orientation.signs 1 0x80a6)) = box36647_8_gram543_run48 := by decide +kernel

private theorem box36647_8_gram543_run : box36647_8_gram541_right.bind (run row36647Orientation.signs 49 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a47571652165618498649154504295a17691a961) = box36647_8_gram543_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a47571652165618498649154504295a17691a961 box36647_8_gram543_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a4757165 box36647_8_gram543_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a96195617451 box36647_8_gram543_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a084915470838073 box36647_8_gram543_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a67496 box36647_8_gram543_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x80a66085a0848073508260728742a0427042 box36647_8_gram543_run40_eq (box36647_8_gram543_run48_eq))))))

def box36647_8_gram543 : Tree 11 := .close 49 0x80a66085a0848073508260728742a0427042504276918541824081a940a842a6749672a5a475a7657165a0849154708380738742a042804270427691a9619561745142514051502195a642a67496a47571652165618498649154504295a17691a961
private theorem box36647_8_gram543_checked : box36647_8_gram543.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram541_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram543_run (by decide +kernel)

def box36647_8_gram541 : Tree 11 := .split 41 0x71547496915495a1769174519154715495a195a642a67496a475915495a176919154715495a1a961745195a67496915495a17691a9619154715495a19154749295a692a682a686548254a05295a174514251 4 6 (-185463671228635) box36647_8_gram542 box36647_8_gram543
private theorem box36647_8_gram541_checked : box36647_8_gram541.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram540_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram541_run box36647_8_gram541_left_eq box36647_8_gram541_right_eq box36647_8_gram542_checked box36647_8_gram543_checked

private def box36647_8_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram540_right.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a461848654815471545342a45174518541))).map Grid.toRows)
private def box36647_8_gram544_run0 : Option (Grid 11) := box36647_8_gram544_run0Rows.map Grid.ofRows
private theorem box36647_8_gram544_run0_eq : (box36647_8_gram540_right.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a461848654815471545342a45174518541)) = box36647_8_gram544_run0 := by decide +kernel

private def box36647_8_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram544_run0.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a4))).map Grid.toRows)
private def box36647_8_gram544_run8 : Option (Grid 11) := box36647_8_gram544_run8Rows.map Grid.ofRows
private theorem box36647_8_gram544_run8_eq : (box36647_8_gram544_run0.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a4)) = box36647_8_gram544_run8 := by decide +kernel

private def box36647_8_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram544_run8.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541))).map Grid.toRows)
private def box36647_8_gram544_run16 : Option (Grid 11) := box36647_8_gram544_run16Rows.map Grid.ofRows
private theorem box36647_8_gram544_run16_eq : (box36647_8_gram544_run8.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541)) = box36647_8_gram544_run16 := by decide +kernel

private def box36647_8_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram544_run16.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385))).map Grid.toRows)
private def box36647_8_gram544_run24 : Option (Grid 11) := box36647_8_gram544_run24Rows.map Grid.ofRows
private theorem box36647_8_gram544_run24_eq : (box36647_8_gram544_run16.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385)) = box36647_8_gram544_run24 := by decide +kernel

private def box36647_8_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram544_run24.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a56385715463727691))).map Grid.toRows)
private def box36647_8_gram544_run32 : Option (Grid 11) := box36647_8_gram544_run32Rows.map Grid.ofRows
private theorem box36647_8_gram544_run32_eq : (box36647_8_gram544_run24.bind (run row36647Orientation.signs 8 0x8743748243824372873232107496317642a56385715463727691)) = box36647_8_gram544_run32 := by decide +kernel

private def box36647_8_gram544_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram544_run32.bind (run row36647Orientation.signs 5 0x87437482438243728732))).map Grid.toRows)
private def box36647_8_gram544_run40 : Option (Grid 11) := box36647_8_gram544_run40Rows.map Grid.ofRows
private theorem box36647_8_gram544_run40_eq : (box36647_8_gram544_run32.bind (run row36647Orientation.signs 5 0x87437482438243728732)) = box36647_8_gram544_run40 := by decide +kernel

private theorem box36647_8_gram544_run : box36647_8_gram540_right.bind (run row36647Orientation.signs 45 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a461848654815471545342a45174518541) = box36647_8_gram544_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a461848654815471545342a45174518541 box36647_8_gram544_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a4 box36647_8_gram544_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541 box36647_8_gram544_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385 box36647_8_gram544_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x8743748243824372873232107496317642a56385715463727691 box36647_8_gram544_run32_eq (box36647_8_gram544_run40_eq)))))

def box36647_8_gram544 : Tree 11 := .close 45 0x8743748243824372873232107496317642a5638571546372769174518541321053a774963176a3856385a765876591a481a47154769174518541312063a882a6a385a475216591a481a461848654815471545342a45174518541
private theorem box36647_8_gram544_checked : box36647_8_gram544.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram540_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram544_run (by decide +kernel)

def box36647_8_gram540 : Tree 11 := .split 11 0x42a67496769181a971657691a9614251a26521656152 4 5 (160217974637284) box36647_8_gram541 box36647_8_gram544
private theorem box36647_8_gram540_checked : box36647_8_gram540.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram539_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram540_run box36647_8_gram540_left_eq box36647_8_gram540_right_eq box36647_8_gram541_checked box36647_8_gram544_checked

private def box36647_8_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram539_right.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a2657165216591a486547154615276917451))).map Grid.toRows)
private def box36647_8_gram545_run0 : Option (Grid 11) := box36647_8_gram545_run0Rows.map Grid.ofRows
private theorem box36647_8_gram545_run0_eq : (box36647_8_gram539_right.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a2657165216591a486547154615276917451)) = box36647_8_gram545_run0 := by decide +kernel

private def box36647_8_gram545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run0.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a265))).map Grid.toRows)
private def box36647_8_gram545_run8 : Option (Grid 11) := box36647_8_gram545_run8Rows.map Grid.ofRows
private theorem box36647_8_gram545_run8_eq : (box36647_8_gram545_run0.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a265)) = box36647_8_gram545_run8 := by decide +kernel

private def box36647_8_gram545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run8.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a96142513120))).map Grid.toRows)
private def box36647_8_gram545_run16 : Option (Grid 11) := box36647_8_gram545_run16Rows.map Grid.ofRows
private theorem box36647_8_gram545_run16_eq : (box36647_8_gram545_run8.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a96142513120)) = box36647_8_gram545_run16 := by decide +kernel

private def box36647_8_gram545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run16.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a4))).map Grid.toRows)
private def box36647_8_gram545_run24 : Option (Grid 11) := box36647_8_gram545_run24Rows.map Grid.ofRows
private theorem box36647_8_gram545_run24_eq : (box36647_8_gram545_run16.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a4)) = box36647_8_gram545_run24 := by decide +kernel

private def box36647_8_gram545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run24.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a47154))).map Grid.toRows)
private def box36647_8_gram545_run32 : Option (Grid 11) := box36647_8_gram545_run32Rows.map Grid.ofRows
private theorem box36647_8_gram545_run32_eq : (box36647_8_gram545_run24.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a47154)) = box36647_8_gram545_run32 := by decide +kernel

private def box36647_8_gram545_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run32.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a385715470427691))).map Grid.toRows)
private def box36647_8_gram545_run40 : Option (Grid 11) := box36647_8_gram545_run40Rows.map Grid.ofRows
private theorem box36647_8_gram545_run40_eq : (box36647_8_gram545_run32.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a385715470427691)) = box36647_8_gram545_run40 := by decide +kernel

private def box36647_8_gram545_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run40.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a34287327691321074963176715463724372))).map Grid.toRows)
private def box36647_8_gram545_run48 : Option (Grid 11) := box36647_8_gram545_run48Rows.map Grid.ofRows
private theorem box36647_8_gram545_run48_eq : (box36647_8_gram545_run40.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a34287327691321074963176715463724372)) = box36647_8_gram545_run48 := by decide +kernel

private def box36647_8_gram545_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run48.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342))).map Grid.toRows)
private def box36647_8_gram545_run56 : Option (Grid 11) := box36647_8_gram545_run56Rows.map Grid.ofRows
private theorem box36647_8_gram545_run56_eq : (box36647_8_gram545_run48.bind (run row36647Orientation.signs 8 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342)) = box36647_8_gram545_run56 := by decide +kernel

private def box36647_8_gram545_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run56.bind (run row36647Orientation.signs 8 0x41757183814374824382437231728742873231203210))).map Grid.toRows)
private def box36647_8_gram545_run64 : Option (Grid 11) := box36647_8_gram545_run64Rows.map Grid.ofRows
private theorem box36647_8_gram545_run64_eq : (box36647_8_gram545_run56.bind (run row36647Orientation.signs 8 0x41757183814374824382437231728742873231203210)) = box36647_8_gram545_run64 := by decide +kernel

private def box36647_8_gram545_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram545_run64.bind (run row36647Orientation.signs 3 0x417571838143))).map Grid.toRows)
private def box36647_8_gram545_run72 : Option (Grid 11) := box36647_8_gram545_run72Rows.map Grid.ofRows
private theorem box36647_8_gram545_run72_eq : (box36647_8_gram545_run64.bind (run row36647Orientation.signs 3 0x417571838143)) = box36647_8_gram545_run72 := by decide +kernel

private theorem box36647_8_gram545_run : box36647_8_gram539_right.bind (run row36647Orientation.signs 75 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a2657165216591a486547154615276917451) = box36647_8_gram545_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a2657165216591a486547154615276917451 box36647_8_gram545_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a265 box36647_8_gram545_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a96142513120 box36647_8_gram545_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a4 box36647_8_gram545_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a47154 box36647_8_gram545_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a385715470427691 box36647_8_gram545_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a34287327691321074963176715463724372 box36647_8_gram545_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342 box36647_8_gram545_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x41757183814374824382437231728742873231203210 box36647_8_gram545_run64_eq (box36647_8_gram545_run72_eq)))))))))

def box36647_8_gram545 : Tree 11 := .close 75 0x4175718381437482438243723172874287323120321031973287749693a4715443828742a342873276913210749631767154637243727691327063a87496a38571547042769140518541504181a95387749698a4715487427691a9614051854181a9749698a491a48254715450427691a9614251312082a6749672a542a5a475a7657465a2657165216591a486547154615276917451
private theorem box36647_8_gram545_checked : box36647_8_gram545.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram539_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram545_run (by decide +kernel)

def box36647_8_gram539 : Tree 11 := .split 57 0x7496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a47591a47154769174517496a4757154a79176917451749671547691749671547691a961749671546152769121a66184615281a991a4a964a496769498648654 5 6 (71858036567557) box36647_8_gram540 box36647_8_gram545
private theorem box36647_8_gram539_checked : box36647_8_gram539.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram538_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram539_run box36647_8_gram539_left_eq box36647_8_gram539_right_eq box36647_8_gram540_checked box36647_8_gram545_checked

private def box36647_8_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram538_right.bind (run row36647Orientation.signs 8 0x7154749676917154749676917154749676917154749691647691a961618481a991646152a96121a6618481a991a47694a9649864))).map Grid.toRows)
private def box36647_8_gram546_run0 : Option (Grid 11) := box36647_8_gram546_run0Rows.map Grid.ofRows
private theorem box36647_8_gram546_run0_eq : (box36647_8_gram538_right.bind (run row36647Orientation.signs 8 0x7154749676917154749676917154749676917154749691647691a961618481a991646152a96121a6618481a991a47694a9649864)) = box36647_8_gram546_run0 := by decide +kernel

private def box36647_8_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram546_run0.bind (run row36647Orientation.signs 8 0x7154749676917154749676917154749676917154749691647691a961618481a991646152))).map Grid.toRows)
private def box36647_8_gram546_run8 : Option (Grid 11) := box36647_8_gram546_run8Rows.map Grid.ofRows
private theorem box36647_8_gram546_run8_eq : (box36647_8_gram546_run0.bind (run row36647Orientation.signs 8 0x7154749676917154749676917154749676917154749691647691a961618481a991646152)) = box36647_8_gram546_run8 := by decide +kernel

private def box36647_8_gram546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram546_run8.bind (run row36647Orientation.signs 8 0x7154749676917154749676917154749676917154))).map Grid.toRows)
private def box36647_8_gram546_run16 : Option (Grid 11) := box36647_8_gram546_run16Rows.map Grid.ofRows
private theorem box36647_8_gram546_run16_eq : (box36647_8_gram546_run8.bind (run row36647Orientation.signs 8 0x7154749676917154749676917154749676917154)) = box36647_8_gram546_run16 := by decide +kernel

private def box36647_8_gram546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram546_run16.bind (run row36647Orientation.signs 2 0x71547496))).map Grid.toRows)
private def box36647_8_gram546_run24 : Option (Grid 11) := box36647_8_gram546_run24Rows.map Grid.ofRows
private theorem box36647_8_gram546_run24_eq : (box36647_8_gram546_run16.bind (run row36647Orientation.signs 2 0x71547496)) = box36647_8_gram546_run24 := by decide +kernel

private theorem box36647_8_gram546_run : box36647_8_gram538_right.bind (run row36647Orientation.signs 26 0x7154749676917154749676917154749676917154749691647691a961618481a991646152a96121a6618481a991a47694a9649864) = box36647_8_gram546_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x7154749676917154749676917154749676917154749691647691a961618481a991646152a96121a6618481a991a47694a9649864 box36647_8_gram546_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x7154749676917154749676917154749676917154749691647691a961618481a991646152 box36647_8_gram546_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x7154749676917154749676917154749676917154 box36647_8_gram546_run16_eq (box36647_8_gram546_run24_eq)))

private def box36647_8_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram546_run24 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram546_left : Option (Grid 11) := box36647_8_gram546_leftRows.map Grid.ofRows
private theorem box36647_8_gram546_left_eq : splitChild? row36647Orientation.signs box36647_8_gram546_run24 0 0 5 6 (71858036567557) false = box36647_8_gram546_left := by decide +kernel

private def box36647_8_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram546_run24 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram546_right : Option (Grid 11) := box36647_8_gram546_rightRows.map Grid.ofRows
private theorem box36647_8_gram546_right_eq : splitChild? row36647Orientation.signs box36647_8_gram546_run24 0 0 5 6 (71858036567557) true = box36647_8_gram546_right := by decide +kernel

private def box36647_8_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram546_left.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691a9613120a26571652165916461527691))).map Grid.toRows)
private def box36647_8_gram547_run0 : Option (Grid 11) := box36647_8_gram547_run0Rows.map Grid.ofRows
private theorem box36647_8_gram547_run0_eq : (box36647_8_gram546_left.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691a9613120a26571652165916461527691)) = box36647_8_gram547_run0 := by decide +kernel

private def box36647_8_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram547_run0.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691))).map Grid.toRows)
private def box36647_8_gram547_run8 : Option (Grid 11) := box36647_8_gram547_run8Rows.map Grid.ofRows
private theorem box36647_8_gram547_run8_eq : (box36647_8_gram547_run0.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691)) = box36647_8_gram547_run8 := by decide +kernel

private def box36647_8_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram547_run8.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a791))).map Grid.toRows)
private def box36647_8_gram547_run16 : Option (Grid 11) := box36647_8_gram547_run16Rows.map Grid.ofRows
private theorem box36647_8_gram547_run16_eq : (box36647_8_gram547_run8.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a791)) = box36647_8_gram547_run16 := by decide +kernel

private def box36647_8_gram547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram547_run16.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a4317276913120))).map Grid.toRows)
private def box36647_8_gram547_run24 : Option (Grid 11) := box36647_8_gram547_run24Rows.map Grid.ofRows
private theorem box36647_8_gram547_run24_eq : (box36647_8_gram547_run16.bind (run row36647Orientation.signs 8 0x82767685827387327691321082a68765716586a4317276913120)) = box36647_8_gram547_run24 := by decide +kernel

private def box36647_8_gram547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram547_run24.bind (run row36647Orientation.signs 5 0x82767685827387327691))).map Grid.toRows)
private def box36647_8_gram547_run32 : Option (Grid 11) := box36647_8_gram547_run32Rows.map Grid.ofRows
private theorem box36647_8_gram547_run32_eq : (box36647_8_gram547_run24.bind (run row36647Orientation.signs 5 0x82767685827387327691)) = box36647_8_gram547_run32 := by decide +kernel

private theorem box36647_8_gram547_run : box36647_8_gram546_left.bind (run row36647Orientation.signs 37 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691a9613120a26571652165916461527691) = box36647_8_gram547_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691a9613120a26571652165916461527691 box36647_8_gram547_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691 box36647_8_gram547_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a791 box36647_8_gram547_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x82767685827387327691321082a68765716586a4317276913120 box36647_8_gram547_run24_eq (box36647_8_gram547_run32_eq))))

def box36647_8_gram547 : Tree 11 := .close 37 0x82767685827387327691321082a68765716586a43172769131203210319772a5a475a765716593a1a7917691746185413120321081a971657691a9613120a26571652165916461527691
private theorem box36647_8_gram547_checked : box36647_8_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram546_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram547_run (by decide +kernel)

private def box36647_8_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram546_right.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5a475a765a2657165216591646152a791))).map Grid.toRows)
private def box36647_8_gram548_run0 : Option (Grid 11) := box36647_8_gram548_run0Rows.map Grid.ofRows
private theorem box36647_8_gram548_run0_eq : (box36647_8_gram546_right.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5a475a765a2657165216591646152a791)) = box36647_8_gram548_run0 := by decide +kernel

private def box36647_8_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run0.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5))).map Grid.toRows)
private def box36647_8_gram548_run8 : Option (Grid 11) := box36647_8_gram548_run8Rows.map Grid.ofRows
private theorem box36647_8_gram548_run8_eq : (box36647_8_gram548_run0.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5)) = box36647_8_gram548_run8 := by decide +kernel

private def box36647_8_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run8.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a482547154))).map Grid.toRows)
private def box36647_8_gram548_run16 : Option (Grid 11) := box36647_8_gram548_run16Rows.map Grid.ofRows
private theorem box36647_8_gram548_run16_eq : (box36647_8_gram548_run8.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a482547154)) = box36647_8_gram548_run16 := by decide +kernel

private def box36647_8_gram548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run16.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a6))).map Grid.toRows)
private def box36647_8_gram548_run24 : Option (Grid 11) := box36647_8_gram548_run24Rows.map Grid.ofRows
private theorem box36647_8_gram548_run24_eq : (box36647_8_gram548_run16.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a6)) = box36647_8_gram548_run24 := by decide +kernel

private def box36647_8_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run24.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372))).map Grid.toRows)
private def box36647_8_gram548_run32 : Option (Grid 11) := box36647_8_gram548_run32Rows.map Grid.ofRows
private theorem box36647_8_gram548_run32_eq : (box36647_8_gram548_run24.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372)) = box36647_8_gram548_run32 := by decide +kernel

private def box36647_8_gram548_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run32.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a87496715493726372))).map Grid.toRows)
private def box36647_8_gram548_run40 : Option (Grid 11) := box36647_8_gram548_run40Rows.map Grid.ofRows
private theorem box36647_8_gram548_run40_eq : (box36647_8_gram548_run32.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a87496715493726372)) = box36647_8_gram548_run40 := by decide +kernel

private def box36647_8_gram548_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run40.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a8749631767154))).map Grid.toRows)
private def box36647_8_gram548_run48 : Option (Grid 11) := box36647_8_gram548_run48Rows.map Grid.ofRows
private theorem box36647_8_gram548_run48_eq : (box36647_8_gram548_run40.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a34287327691321063a843a8749631767154)) = box36647_8_gram548_run48 := by decide +kernel

private def box36647_8_gram548_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run48.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a342))).map Grid.toRows)
private def box36647_8_gram548_run56 : Option (Grid 11) := box36647_8_gram548_run56Rows.map Grid.ofRows
private theorem box36647_8_gram548_run56_eq : (box36647_8_gram548_run48.bind (run row36647Orientation.signs 8 0x649343829372321063a882a631767154748286726372a342)) = box36647_8_gram548_run56 := by decide +kernel

private def box36647_8_gram548_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram548_run56.bind (run row36647Orientation.signs 4 0x6493438293723210))).map Grid.toRows)
private def box36647_8_gram548_run64 : Option (Grid 11) := box36647_8_gram548_run64Rows.map Grid.ofRows
private theorem box36647_8_gram548_run64_eq : (box36647_8_gram548_run56.bind (run row36647Orientation.signs 4 0x6493438293723210)) = box36647_8_gram548_run64 := by decide +kernel

private theorem box36647_8_gram548_run : box36647_8_gram546_right.bind (run row36647Orientation.signs 68 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5a475a765a2657165216591646152a791) = box36647_8_gram548_run64 :=
  run_from_eq row36647Orientation.signs 8 60 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5a475a765a2657165216591646152a791 box36647_8_gram548_run0_eq (run_from_eq row36647Orientation.signs 8 52 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5 box36647_8_gram548_run8_eq (run_from_eq row36647Orientation.signs 8 44 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a482547154 box36647_8_gram548_run16_eq (run_from_eq row36647Orientation.signs 8 36 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a6 box36647_8_gram548_run24_eq (run_from_eq row36647Orientation.signs 8 28 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372 box36647_8_gram548_run32_eq (run_from_eq row36647Orientation.signs 8 20 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a87496715493726372 box36647_8_gram548_run40_eq (run_from_eq row36647Orientation.signs 8 12 0x649343829372321063a882a631767154748286726372a34287327691321063a843a8749631767154 box36647_8_gram548_run48_eq (run_from_eq row36647Orientation.signs 8 4 0x649343829372321063a882a631767154748286726372a342 box36647_8_gram548_run56_eq (box36647_8_gram548_run64_eq))))))))

def box36647_8_gram548 : Tree 11 := .close 68 0x649343829372321063a882a631767154748286726372a34287327691321063a843a87496317671547691a391312063a874967154937263727691a391327031203210749671549372745270427691a96140513120321082a674964296927686a492a491a48254715450427691a46174514251312042a672a5a475a765a2657165216591646152a791
private theorem box36647_8_gram548_checked : box36647_8_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram546_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram548_run (by decide +kernel)

def box36647_8_gram546 : Tree 11 := .split 26 0x7154749676917154749676917154749676917154749691647691a961618481a991646152a96121a6618481a991a47694a9649864 5 6 (71858036567557) box36647_8_gram547 box36647_8_gram548
private theorem box36647_8_gram546_checked : box36647_8_gram546.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram538_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram546_run box36647_8_gram546_left_eq box36647_8_gram546_right_eq box36647_8_gram547_checked box36647_8_gram548_checked

def box36647_8_gram538 : Tree 11 := .split 6 0x215074515041715474514051 4 6 (-172840822932960) box36647_8_gram539 box36647_8_gram546
private theorem box36647_8_gram538_checked : box36647_8_gram538.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram537_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram538_run box36647_8_gram538_left_eq box36647_8_gram538_right_eq box36647_8_gram539_checked box36647_8_gram546_checked

private def box36647_8_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram537_right.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a982a698a491a47694a9648654a4517451))).map Grid.toRows)
private def box36647_8_gram549_run0 : Option (Grid 11) := box36647_8_gram549_run0Rows.map Grid.ofRows
private theorem box36647_8_gram549_run0_eq : (box36647_8_gram537_right.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a982a698a491a47694a9648654a4517451)) = box36647_8_gram549_run0 := by decide +kernel

private def box36647_8_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run0.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a9))).map Grid.toRows)
private def box36647_8_gram549_run8 : Option (Grid 11) := box36647_8_gram549_run8Rows.map Grid.ofRows
private theorem box36647_8_gram549_run8_eq : (box36647_8_gram549_run0.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a9)) = box36647_8_gram549_run8 := by decide +kernel

private def box36647_8_gram549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run8.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9))).map Grid.toRows)
private def box36647_8_gram549_run16 : Option (Grid 11) := box36647_8_gram549_run16Rows.map Grid.ofRows
private theorem box36647_8_gram549_run16_eq : (box36647_8_gram549_run8.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9)) = box36647_8_gram549_run16 := by decide +kernel

private def box36647_8_gram549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run16.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a4))).map Grid.toRows)
private def box36647_8_gram549_run24 : Option (Grid 11) := box36647_8_gram549_run24Rows.map Grid.ofRows
private theorem box36647_8_gram549_run24_eq : (box36647_8_gram549_run16.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a4)) = box36647_8_gram549_run24 := by decide +kernel

private def box36647_8_gram549_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run24.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a46184))).map Grid.toRows)
private def box36647_8_gram549_run32 : Option (Grid 11) := box36647_8_gram549_run32Rows.map Grid.ofRows
private theorem box36647_8_gram549_run32_eq : (box36647_8_gram549_run24.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a46184)) = box36647_8_gram549_run32 := by decide +kernel

private def box36647_8_gram549_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run32.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a961))).map Grid.toRows)
private def box36647_8_gram549_run40 : Option (Grid 11) := box36647_8_gram549_run40Rows.map Grid.ofRows
private theorem box36647_8_gram549_run40_eq : (box36647_8_gram549_run32.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a961)) = box36647_8_gram549_run40 := by decide +kernel

private def box36647_8_gram549_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run40.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961))).map Grid.toRows)
private def box36647_8_gram549_run48 : Option (Grid 11) := box36647_8_gram549_run48Rows.map Grid.ofRows
private theorem box36647_8_gram549_run48_eq : (box36647_8_gram549_run40.bind (run row36647Orientation.signs 8 0x21a97496618471547691745164a9749671547691a961)) = box36647_8_gram549_run48 := by decide +kernel

private def box36647_8_gram549_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_run48.bind (run row36647Orientation.signs 3 0x21a974966184))).map Grid.toRows)
private def box36647_8_gram549_run56 : Option (Grid 11) := box36647_8_gram549_run56Rows.map Grid.ofRows
private theorem box36647_8_gram549_run56_eq : (box36647_8_gram549_run48.bind (run row36647Orientation.signs 3 0x21a974966184)) = box36647_8_gram549_run56 := by decide +kernel

private theorem box36647_8_gram549_run : box36647_8_gram537_right.bind (run row36647Orientation.signs 59 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a982a698a491a47694a9648654a4517451) = box36647_8_gram549_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a982a698a491a47694a9648654a4517451 box36647_8_gram549_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a9 box36647_8_gram549_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9 box36647_8_gram549_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a4 box36647_8_gram549_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a46184 box36647_8_gram549_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a961 box36647_8_gram549_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x21a97496618471547691745164a9749671547691a961 box36647_8_gram549_run48_eq (box36647_8_gram549_run56_eq)))))))

private def box36647_8_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram549_run56 0 0 5 6 (71858036567557) false).map Grid.toRows)
private def box36647_8_gram549_left : Option (Grid 11) := box36647_8_gram549_leftRows.map Grid.ofRows
private theorem box36647_8_gram549_left_eq : splitChild? row36647Orientation.signs box36647_8_gram549_run56 0 0 5 6 (71858036567557) false = box36647_8_gram549_left := by decide +kernel

private def box36647_8_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram549_run56 0 0 5 6 (71858036567557) true).map Grid.toRows)
private def box36647_8_gram549_right : Option (Grid 11) := box36647_8_gram549_rightRows.map Grid.ofRows
private theorem box36647_8_gram549_right_eq : splitChild? row36647Orientation.signs box36647_8_gram549_run56 0 0 5 6 (71858036567557) true = box36647_8_gram549_right := by decide +kernel

private def box36647_8_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_left.bind (run row36647Orientation.signs 3 0x716576916152))).map Grid.toRows)
private def box36647_8_gram550_run0 : Option (Grid 11) := box36647_8_gram550_run0Rows.map Grid.ofRows
private theorem box36647_8_gram550_run0_eq : (box36647_8_gram549_left.bind (run row36647Orientation.signs 3 0x716576916152)) = box36647_8_gram550_run0 := by decide +kernel

private theorem box36647_8_gram550_run : box36647_8_gram549_left.bind (run row36647Orientation.signs 3 0x716576916152) = box36647_8_gram550_run0 :=
  box36647_8_gram550_run0_eq

private def box36647_8_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram550_run0 0 0 4 6 (-169713069479374) false).map Grid.toRows)
private def box36647_8_gram550_left : Option (Grid 11) := box36647_8_gram550_leftRows.map Grid.ofRows
private theorem box36647_8_gram550_left_eq : splitChild? row36647Orientation.signs box36647_8_gram550_run0 0 0 4 6 (-169713069479374) false = box36647_8_gram550_left := by decide +kernel

private def box36647_8_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram550_run0 0 0 4 6 (-169713069479374) true).map Grid.toRows)
private def box36647_8_gram550_right : Option (Grid 11) := box36647_8_gram550_rightRows.map Grid.ofRows
private theorem box36647_8_gram550_right_eq : splitChild? row36647Orientation.signs box36647_8_gram550_run0 0 0 4 6 (-169713069479374) true = box36647_8_gram550_right := by decide +kernel

private def box36647_8_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram550_left.bind (run row36647Orientation.signs 2 0xa054a496))).map Grid.toRows)
private def box36647_8_gram551_run0 : Option (Grid 11) := box36647_8_gram551_run0Rows.map Grid.ofRows
private theorem box36647_8_gram551_run0_eq : (box36647_8_gram550_left.bind (run row36647Orientation.signs 2 0xa054a496)) = box36647_8_gram551_run0 := by decide +kernel

private theorem box36647_8_gram551_run : box36647_8_gram550_left.bind (run row36647Orientation.signs 2 0xa054a496) = box36647_8_gram551_run0 :=
  box36647_8_gram551_run0_eq

def box36647_8_gram551 : Tree 11 := .close 2 0xa054a496
private theorem box36647_8_gram551_checked : box36647_8_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram550_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram551_run (by decide +kernel)

private def box36647_8_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram550_right.bind (run row36647Orientation.signs 8 0x8732321031978765716593a17691a961854131207165216561847691))).map Grid.toRows)
private def box36647_8_gram552_run0 : Option (Grid 11) := box36647_8_gram552_run0Rows.map Grid.ofRows
private theorem box36647_8_gram552_run0_eq : (box36647_8_gram550_right.bind (run row36647Orientation.signs 8 0x8732321031978765716593a17691a961854131207165216561847691)) = box36647_8_gram552_run0 := by decide +kernel

private def box36647_8_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram552_run0.bind (run row36647Orientation.signs 6 0x8732321031978765716593a1))).map Grid.toRows)
private def box36647_8_gram552_run8 : Option (Grid 11) := box36647_8_gram552_run8Rows.map Grid.ofRows
private theorem box36647_8_gram552_run8_eq : (box36647_8_gram552_run0.bind (run row36647Orientation.signs 6 0x8732321031978765716593a1)) = box36647_8_gram552_run8 := by decide +kernel

private theorem box36647_8_gram552_run : box36647_8_gram550_right.bind (run row36647Orientation.signs 14 0x8732321031978765716593a17691a961854131207165216561847691) = box36647_8_gram552_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x8732321031978765716593a17691a961854131207165216561847691 box36647_8_gram552_run0_eq (box36647_8_gram552_run8_eq)

def box36647_8_gram552 : Tree 11 := .close 14 0x8732321031978765716593a17691a961854131207165216561847691
private theorem box36647_8_gram552_checked : box36647_8_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram550_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram552_run (by decide +kernel)

def box36647_8_gram550 : Tree 11 := .split 3 0x716576916152 4 6 (-169713069479374) box36647_8_gram551 box36647_8_gram552
private theorem box36647_8_gram550_checked : box36647_8_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram549_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram550_run box36647_8_gram550_left_eq box36647_8_gram550_right_eq box36647_8_gram551_checked box36647_8_gram552_checked

private def box36647_8_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram549_right.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a2656184865471546152a7917691a9617451))).map Grid.toRows)
private def box36647_8_gram553_run0 : Option (Grid 11) := box36647_8_gram553_run0Rows.map Grid.ofRows
private theorem box36647_8_gram553_run0_eq : (box36647_8_gram549_right.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a2656184865471546152a7917691a9617451)) = box36647_8_gram553_run0 := by decide +kernel

private def box36647_8_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run0.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a265))).map Grid.toRows)
private def box36647_8_gram553_run8 : Option (Grid 11) := box36647_8_gram553_run8Rows.map Grid.ofRows
private theorem box36647_8_gram553_run8_eq : (box36647_8_gram553_run0.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a265)) = box36647_8_gram553_run8 := by decide +kernel

private def box36647_8_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run8.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a9))).map Grid.toRows)
private def box36647_8_gram553_run16 : Option (Grid 11) := box36647_8_gram553_run16Rows.map Grid.ofRows
private theorem box36647_8_gram553_run16_eq : (box36647_8_gram553_run8.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a9)) = box36647_8_gram553_run16 := by decide +kernel

private def box36647_8_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run16.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a485946184986471549372))).map Grid.toRows)
private def box36647_8_gram553_run24 : Option (Grid 11) := box36647_8_gram553_run24Rows.map Grid.ofRows
private theorem box36647_8_gram553_run24_eq : (box36647_8_gram553_run16.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a485946184986471549372)) = box36647_8_gram553_run24 := by decide +kernel

private def box36647_8_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run24.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a853877496))).map Grid.toRows)
private def box36647_8_gram553_run32 : Option (Grid 11) := box36647_8_gram553_run32Rows.map Grid.ofRows
private theorem box36647_8_gram553_run32_eq : (box36647_8_gram553_run24.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a853877496)) = box36647_8_gram553_run32 := by decide +kernel

private def box36647_8_gram553_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run32.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a9619561))).map Grid.toRows)
private def box36647_8_gram553_run40 : Option (Grid 11) := box36647_8_gram553_run40Rows.map Grid.ofRows
private theorem box36647_8_gram553_run40_eq : (box36647_8_gram553_run32.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a9619561)) = box36647_8_gram553_run40 := by decide +kernel

private def box36647_8_gram553_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run40.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a8749692763176638542858594))).map Grid.toRows)
private def box36647_8_gram553_run48 : Option (Grid 11) := box36647_8_gram553_run48Rows.map Grid.ofRows
private theorem box36647_8_gram553_run48_eq : (box36647_8_gram553_run40.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a8749692763176638542858594)) = box36647_8_gram553_run48 := by decide +kernel

private def box36647_8_gram553_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run48.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a9))).map Grid.toRows)
private def box36647_8_gram553_run56 : Option (Grid 11) := box36647_8_gram553_run56Rows.map Grid.ofRows
private theorem box36647_8_gram553_run56_eq : (box36647_8_gram553_run48.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a9)) = box36647_8_gram553_run56 := by decide +kernel

private def box36647_8_gram553_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run56.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372))).map Grid.toRows)
private def box36647_8_gram553_run64 : Option (Grid 11) := box36647_8_gram553_run64Rows.map Grid.ofRows
private theorem box36647_8_gram553_run64_eq : (box36647_8_gram553_run56.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372)) = box36647_8_gram553_run64 := by decide +kernel

private def box36647_8_gram553_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run64.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5))).map Grid.toRows)
private def box36647_8_gram553_run72 : Option (Grid 11) := box36647_8_gram553_run72Rows.map Grid.ofRows
private theorem box36647_8_gram553_run72_eq : (box36647_8_gram553_run64.bind (run row36647Orientation.signs 8 0x43212130312021a94397749692763276317672a5)) = box36647_8_gram553_run72 := by decide +kernel

private def box36647_8_gram553_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram553_run72.bind (run row36647Orientation.signs 2 0x43212130))).map Grid.toRows)
private def box36647_8_gram553_run80 : Option (Grid 11) := box36647_8_gram553_run80Rows.map Grid.ofRows
private theorem box36647_8_gram553_run80_eq : (box36647_8_gram553_run72.bind (run row36647Orientation.signs 2 0x43212130)) = box36647_8_gram553_run80 := by decide +kernel

private theorem box36647_8_gram553_run : box36647_8_gram549_right.bind (run row36647Orientation.signs 82 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a2656184865471546152a7917691a9617451) = box36647_8_gram553_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a2656184865471546152a7917691a9617451 box36647_8_gram553_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a265 box36647_8_gram553_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a9 box36647_8_gram553_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a485946184986471549372 box36647_8_gram553_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a853877496 box36647_8_gram553_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a9619561 box36647_8_gram553_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a8749692763176638542858594 box36647_8_gram553_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a9 box36647_8_gram553_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372 box36647_8_gram553_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x43212130312021a94397749692763276317672a5 box36647_8_gram553_run72_eq (box36647_8_gram553_run80_eq))))))))))

def box36647_8_gram553 : Tree 11 := .close 82 0x43212130312021a94397749692763276317672a5a7858594618498647154748298729372637287327691936142513120321064a921a963a874969276317663854285859461849864825471547691a391a961956142513120321064a921a963a8538774969276a38591a48594618498647154937287427691a96195614251312064a921a998a682a67496927672a5a4757465a2656184865471546152a7917691a9617451
private theorem box36647_8_gram553_checked : box36647_8_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram549_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram553_run (by decide +kernel)

def box36647_8_gram549 : Tree 11 := .split 59 0x21a97496618471547691745164a9749671547691a961745174966184715464a974967691a96164a991a46184a96164a981a991a4618471546152a961745181a921a9927691a46184715461527691a961745181a921a9927691a47154a96174516184715481a982a698a491a47694a9648654a4517451 5 6 (71858036567557) box36647_8_gram550 box36647_8_gram553
private theorem box36647_8_gram549_checked : box36647_8_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram537_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram549_run box36647_8_gram549_left_eq box36647_8_gram549_right_eq box36647_8_gram550_checked box36647_8_gram553_checked

def box36647_8_gram537 : Tree 11 := .split 2 0xa2656152 4 5 (172840822932959) box36647_8_gram538 box36647_8_gram549
theorem box36647_8_gram537_checked : box36647_8_gram537.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram531_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram537_run box36647_8_gram537_left_eq box36647_8_gram537_right_eq box36647_8_gram538_checked box36647_8_gram549_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
