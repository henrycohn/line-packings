module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box01.Bounds

/-! # Gram checks for row 36647 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_1_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram62_left.bind (run row36647Orientation.signs 2 0x21a5a265))).map Grid.toRows)
private def box36647_1_gram63_run0 : Option (Grid 11) := box36647_1_gram63_run0Rows.map Grid.ofRows
private theorem box36647_1_gram63_run0_eq : (box36647_1_gram62_left.bind (run row36647Orientation.signs 2 0x21a5a265)) = box36647_1_gram63_run0 := by decide +kernel

private theorem box36647_1_gram63_run : box36647_1_gram62_left.bind (run row36647Orientation.signs 2 0x21a5a265) = box36647_1_gram63_run0 :=
  box36647_1_gram63_run0_eq

private def box36647_1_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram63_run0 0 0 4 5 (13651265089218) false).map Grid.toRows)
private def box36647_1_gram63_left : Option (Grid 11) := box36647_1_gram63_leftRows.map Grid.ofRows
private theorem box36647_1_gram63_left_eq : splitChild? row36647Orientation.signs box36647_1_gram63_run0 0 0 4 5 (13651265089218) false = box36647_1_gram63_left := by decide +kernel

private def box36647_1_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram63_run0 0 0 4 5 (13651265089218) true).map Grid.toRows)
private def box36647_1_gram63_right : Option (Grid 11) := box36647_1_gram63_rightRows.map Grid.ofRows
private theorem box36647_1_gram63_right_eq : splitChild? row36647Orientation.signs box36647_1_gram63_run0 0 0 4 5 (13651265089218) true = box36647_1_gram63_right := by decide +kernel

private def box36647_1_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram63_left.bind (run row36647Orientation.signs 3 0x9154a4517451))).map Grid.toRows)
private def box36647_1_gram64_run0 : Option (Grid 11) := box36647_1_gram64_run0Rows.map Grid.ofRows
private theorem box36647_1_gram64_run0_eq : (box36647_1_gram63_left.bind (run row36647Orientation.signs 3 0x9154a4517451)) = box36647_1_gram64_run0 := by decide +kernel

private theorem box36647_1_gram64_run : box36647_1_gram63_left.bind (run row36647Orientation.signs 3 0x9154a4517451) = box36647_1_gram64_run0 :=
  box36647_1_gram64_run0_eq

private def box36647_1_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram64_run0 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram64_left : Option (Grid 11) := box36647_1_gram64_leftRows.map Grid.ofRows
private theorem box36647_1_gram64_left_eq : splitChild? row36647Orientation.signs box36647_1_gram64_run0 0 0 4 6 (-169159435637610) false = box36647_1_gram64_left := by decide +kernel

private def box36647_1_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram64_run0 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram64_right : Option (Grid 11) := box36647_1_gram64_rightRows.map Grid.ofRows
private theorem box36647_1_gram64_right_eq : splitChild? row36647Orientation.signs box36647_1_gram64_run0 0 0 4 6 (-169159435637610) true = box36647_1_gram64_right := by decide +kernel

private def box36647_1_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram64_left.bind (run row36647Orientation.signs 7 0x6194915485a621a6869461949564))).map Grid.toRows)
private def box36647_1_gram65_run0 : Option (Grid 11) := box36647_1_gram65_run0Rows.map Grid.ofRows
private theorem box36647_1_gram65_run0_eq : (box36647_1_gram64_left.bind (run row36647Orientation.signs 7 0x6194915485a621a6869461949564)) = box36647_1_gram65_run0 := by decide +kernel

private theorem box36647_1_gram65_run : box36647_1_gram64_left.bind (run row36647Orientation.signs 7 0x6194915485a621a6869461949564) = box36647_1_gram65_run0 :=
  box36647_1_gram65_run0_eq

private def box36647_1_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram65_run0 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram65_left : Option (Grid 11) := box36647_1_gram65_leftRows.map Grid.ofRows
private theorem box36647_1_gram65_left_eq : splitChild? row36647Orientation.signs box36647_1_gram65_run0 0 0 5 6 (117323378788146) false = box36647_1_gram65_left := by decide +kernel

private def box36647_1_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram65_run0 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram65_right : Option (Grid 11) := box36647_1_gram65_rightRows.map Grid.ofRows
private theorem box36647_1_gram65_right_eq : splitChild? row36647Orientation.signs box36647_1_gram65_run0 0 0 5 6 (117323378788146) true = box36647_1_gram65_right := by decide +kernel

private def box36647_1_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram65_left.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a681a686a5a465a2654265216585646152))).map Grid.toRows)
private def box36647_1_gram66_run0 : Option (Grid 11) := box36647_1_gram66_run0Rows.map Grid.ofRows
private theorem box36647_1_gram66_run0_eq : (box36647_1_gram65_left.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a681a686a5a465a2654265216585646152)) = box36647_1_gram66_run0 := by decide +kernel

private def box36647_1_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram66_run0.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a6))).map Grid.toRows)
private def box36647_1_gram66_run8 : Option (Grid 11) := box36647_1_gram66_run8Rows.map Grid.ofRows
private theorem box36647_1_gram66_run8_eq : (box36647_1_gram66_run0.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a6)) = box36647_1_gram66_run8 := by decide +kernel

private def box36647_1_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram66_run8.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a98498649164))).map Grid.toRows)
private def box36647_1_gram66_run16 : Option (Grid 11) := box36647_1_gram66_run16Rows.map Grid.ofRows
private theorem box36647_1_gram66_run16_eq : (box36647_1_gram66_run8.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a98498649164)) = box36647_1_gram66_run16 := by decide +kernel

private def box36647_1_gram66_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram66_run16.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120))).map Grid.toRows)
private def box36647_1_gram66_run24 : Option (Grid 11) := box36647_1_gram66_run24Rows.map Grid.ofRows
private theorem box36647_1_gram66_run24_eq : (box36647_1_gram66_run16.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120)) = box36647_1_gram66_run24 := by decide +kernel

private def box36647_1_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram66_run24.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a69586))).map Grid.toRows)
private def box36647_1_gram66_run32 : Option (Grid 11) := box36647_1_gram66_run32Rows.map Grid.ofRows
private theorem box36647_1_gram66_run32_eq : (box36647_1_gram66_run24.bind (run row36647Orientation.signs 8 0x8073805387928542534270425042438140818041812082103210539785a682a69586)) = box36647_1_gram66_run32 := by decide +kernel

private def box36647_1_gram66_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram66_run32.bind (run row36647Orientation.signs 8 0x807380538792854253427042504243814081))).map Grid.toRows)
private def box36647_1_gram66_run40 : Option (Grid 11) := box36647_1_gram66_run40Rows.map Grid.ofRows
private theorem box36647_1_gram66_run40_eq : (box36647_1_gram66_run32.bind (run row36647Orientation.signs 8 0x807380538792854253427042504243814081)) = box36647_1_gram66_run40 := by decide +kernel

private def box36647_1_gram66_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram66_run40.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_1_gram66_run48 : Option (Grid 11) := box36647_1_gram66_run48Rows.map Grid.ofRows
private theorem box36647_1_gram66_run48_eq : (box36647_1_gram66_run40.bind (run row36647Orientation.signs 1 0x8073)) = box36647_1_gram66_run48 := by decide +kernel

private theorem box36647_1_gram66_run : box36647_1_gram65_left.bind (run row36647Orientation.signs 49 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a681a686a5a465a2654265216585646152) = box36647_1_gram66_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a681a686a5a465a2654265216585646152 box36647_1_gram66_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a6 box36647_1_gram66_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a98498649164 box36647_1_gram66_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120 box36647_1_gram66_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x8073805387928542534270425042438140818041812082103210539785a682a69586 box36647_1_gram66_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x807380538792854253427042504243814081 box36647_1_gram66_run40_eq (box36647_1_gram66_run48_eq))))))

def box36647_1_gram66 : Tree 11 := .close 49 0x8073805387928542534270425042438140818041812082103210539785a682a6958698648654805474929382804182303120321085a692a682a68194a9849864916486546152405150213120321085a642a681a686a5a465a2654265216585646152
private theorem box36647_1_gram66_checked : box36647_1_gram66.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram65_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram66_run (by decide +kernel)

private def box36647_1_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram65_right.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a686a461524051a465a265216550626152))).map Grid.toRows)
private def box36647_1_gram67_run0 : Option (Grid 11) := box36647_1_gram67_run0Rows.map Grid.ofRows
private theorem box36647_1_gram67_run0_eq : (box36647_1_gram65_right.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a686a461524051a465a265216550626152)) = box36647_1_gram67_run0 := by decide +kernel

private def box36647_1_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram67_run0.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a6))).map Grid.toRows)
private def box36647_1_gram67_run8 : Option (Grid 11) := box36647_1_gram67_run8Rows.map Grid.ofRows
private theorem box36647_1_gram67_run8_eq : (box36647_1_gram67_run0.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a6)) = box36647_1_gram67_run8 := by decide +kernel

private def box36647_1_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram67_run8.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a69586))).map Grid.toRows)
private def box36647_1_gram67_run16 : Option (Grid 11) := box36647_1_gram67_run16Rows.map Grid.ofRows
private theorem box36647_1_gram67_run16_eq : (box36647_1_gram67_run8.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a69586)) = box36647_1_gram67_run16 := by decide +kernel

private def box36647_1_gram67_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram67_run16.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a695868065859481949854))).map Grid.toRows)
private def box36647_1_gram67_run24 : Option (Grid 11) := box36647_1_gram67_run24Rows.map Grid.ofRows
private theorem box36647_1_gram67_run24_eq : (box36647_1_gram67_run16.bind (run row36647Orientation.signs 8 0x82108194915480545062608140818120821085a682a681a695868065859481949854)) = box36647_1_gram67_run24 := by decide +kernel

private def box36647_1_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram67_run24.bind (run row36647Orientation.signs 8 0x821081949154805450626081408181208210))).map Grid.toRows)
private def box36647_1_gram67_run32 : Option (Grid 11) := box36647_1_gram67_run32Rows.map Grid.ofRows
private theorem box36647_1_gram67_run32_eq : (box36647_1_gram67_run24.bind (run row36647Orientation.signs 8 0x821081949154805450626081408181208210)) = box36647_1_gram67_run32 := by decide +kernel

private def box36647_1_gram67_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram67_run32.bind (run row36647Orientation.signs 1 0x8210))).map Grid.toRows)
private def box36647_1_gram67_run40 : Option (Grid 11) := box36647_1_gram67_run40Rows.map Grid.ofRows
private theorem box36647_1_gram67_run40_eq : (box36647_1_gram67_run32.bind (run row36647Orientation.signs 1 0x8210)) = box36647_1_gram67_run40 := by decide +kernel

private theorem box36647_1_gram67_run : box36647_1_gram65_right.bind (run row36647Orientation.signs 41 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a686a461524051a465a265216550626152) = box36647_1_gram67_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a686a461524051a465a265216550626152 box36647_1_gram67_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a6 box36647_1_gram67_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a69586 box36647_1_gram67_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x82108194915480545062608140818120821085a682a681a695868065859481949854 box36647_1_gram67_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x821081949154805450626081408181208210 box36647_1_gram67_run32_eq (box36647_1_gram67_run40_eq)))))

def box36647_1_gram67 : Tree 11 := .close 41 0x82108194915480545062608140818120821085a682a681a6958680658594819498548654915485a695868594865485a6958685949864865485a686546052506185a686a461524051a465a265216550626152
private theorem box36647_1_gram67_checked : box36647_1_gram67.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram65_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram67_run (by decide +kernel)

def box36647_1_gram65 : Tree 11 := .split 7 0x6194915485a621a6869461949564 5 6 (117323378788146) box36647_1_gram66 box36647_1_gram67
private theorem box36647_1_gram65_checked : box36647_1_gram65.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram64_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram65_run box36647_1_gram65_left_eq box36647_1_gram65_right_eq box36647_1_gram66_checked box36647_1_gram67_checked

private def box36647_1_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram64_right.bind (run row36647Orientation.signs 8 0x986486a181949864916461523120216561949164615221a66194))).map Grid.toRows)
private def box36647_1_gram68_run0 : Option (Grid 11) := box36647_1_gram68_run0Rows.map Grid.ofRows
private theorem box36647_1_gram68_run0_eq : (box36647_1_gram64_right.bind (run row36647Orientation.signs 8 0x986486a181949864916461523120216561949164615221a66194)) = box36647_1_gram68_run0 := by decide +kernel

private def box36647_1_gram68_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram68_run0.bind (run row36647Orientation.signs 5 0x986486a1819498649164))).map Grid.toRows)
private def box36647_1_gram68_run8 : Option (Grid 11) := box36647_1_gram68_run8Rows.map Grid.ofRows
private theorem box36647_1_gram68_run8_eq : (box36647_1_gram68_run0.bind (run row36647Orientation.signs 5 0x986486a1819498649164)) = box36647_1_gram68_run8 := by decide +kernel

private theorem box36647_1_gram68_run : box36647_1_gram64_right.bind (run row36647Orientation.signs 13 0x986486a181949864916461523120216561949164615221a66194) = box36647_1_gram68_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x986486a181949864916461523120216561949164615221a66194 box36647_1_gram68_run0_eq (box36647_1_gram68_run8_eq)

private def box36647_1_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram68_run8 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram68_left : Option (Grid 11) := box36647_1_gram68_leftRows.map Grid.ofRows
private theorem box36647_1_gram68_left_eq : splitChild? row36647Orientation.signs box36647_1_gram68_run8 0 0 5 6 (117323378788146) false = box36647_1_gram68_left := by decide +kernel

private def box36647_1_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram68_run8 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram68_right : Option (Grid 11) := box36647_1_gram68_rightRows.map Grid.ofRows
private theorem box36647_1_gram68_right_eq : splitChild? row36647Orientation.signs box36647_1_gram68_run8 0 0 5 6 (117323378788146) true = box36647_1_gram68_right := by decide +kernel

private def box36647_1_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram68_left.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465a265a165216581949564856491646152))).map Grid.toRows)
private def box36647_1_gram69_run0 : Option (Grid 11) := box36647_1_gram69_run0Rows.map Grid.ofRows
private theorem box36647_1_gram69_run0_eq : (box36647_1_gram68_left.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465a265a165216581949564856491646152)) = box36647_1_gram69_run0 := by decide +kernel

private def box36647_1_gram69_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram69_run0.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465))).map Grid.toRows)
private def box36647_1_gram69_run8 : Option (Grid 11) := box36647_1_gram69_run8Rows.map Grid.ofRows
private theorem box36647_1_gram69_run8_eq : (box36647_1_gram69_run0.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465)) = box36647_1_gram69_run8 := by decide +kernel

private def box36647_1_gram69_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram69_run8.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a96498646052))).map Grid.toRows)
private def box36647_1_gram69_run16 : Option (Grid 11) := box36647_1_gram69_run16Rows.map Grid.ofRows
private theorem box36647_1_gram69_run16_eq : (box36647_1_gram69_run8.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a96498646052)) = box36647_1_gram69_run16 := by decide +kernel

private def box36647_1_gram69_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram69_run16.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a6))).map Grid.toRows)
private def box36647_1_gram69_run24 : Option (Grid 11) := box36647_1_gram69_run24Rows.map Grid.ofRows
private theorem box36647_1_gram69_run24_eq : (box36647_1_gram69_run16.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a6)) = box36647_1_gram69_run24 := by decide +kernel

private def box36647_1_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram69_run24.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a960985397329792868065708382738792809293826052))).map Grid.toRows)
private def box36647_1_gram69_run32 : Option (Grid 11) := box36647_1_gram69_run32Rows.map Grid.ofRows
private theorem box36647_1_gram69_run32_eq : (box36647_1_gram69_run24.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a960985397329792868065708382738792809293826052)) = box36647_1_gram69_run32 := by decide +kernel

private def box36647_1_gram69_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram69_run32.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a9609853973297))).map Grid.toRows)
private def box36647_1_gram69_run40 : Option (Grid 11) := box36647_1_gram69_run40Rows.map Grid.ofRows
private theorem box36647_1_gram69_run40_eq : (box36647_1_gram69_run32.bind (run row36647Orientation.signs 8 0x8762873286a132517690816082303120321082a9609853973297)) = box36647_1_gram69_run40 := by decide +kernel

private def box36647_1_gram69_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram69_run40.bind (run row36647Orientation.signs 5 0x8762873286a132517690))).map Grid.toRows)
private def box36647_1_gram69_run48 : Option (Grid 11) := box36647_1_gram69_run48Rows.map Grid.ofRows
private theorem box36647_1_gram69_run48_eq : (box36647_1_gram69_run40.bind (run row36647Orientation.signs 5 0x8762873286a132517690)) = box36647_1_gram69_run48 := by decide +kernel

private theorem box36647_1_gram69_run : box36647_1_gram68_left.bind (run row36647Orientation.signs 53 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465a265a165216581949564856491646152) = box36647_1_gram69_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465a265a165216581949564856491646152 box36647_1_gram69_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465 box36647_1_gram69_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a96498646052 box36647_1_gram69_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a6 box36647_1_gram69_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x8762873286a132517690816082303120321082a960985397329792868065708382738792809293826052 box36647_1_gram69_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x8762873286a132517690816082303120321082a9609853973297 box36647_1_gram69_run40_eq (box36647_1_gram69_run48_eq))))))

def box36647_1_gram69 : Tree 11 := .close 53 0x8762873286a132517690816082303120321082a96098539732979286806570838273879280929382605286a150619041604131208210321092a682a681a680658194a984a9649864605286a15061405150213120321085a6a465a265a165216581949564856491646152
private theorem box36647_1_gram69_checked : box36647_1_gram69.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram68_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram69_run (by decide +kernel)

private def box36647_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram68_right.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6a465a265216581949164615260525061))).map Grid.toRows)
private def box36647_1_gram70_run0 : Option (Grid 11) := box36647_1_gram70_run0Rows.map Grid.ofRows
private theorem box36647_1_gram70_run0_eq : (box36647_1_gram68_right.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6a465a265216581949164615260525061)) = box36647_1_gram70_run0 := by decide +kernel

private def box36647_1_gram70_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram70_run0.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6))).map Grid.toRows)
private def box36647_1_gram70_run8 : Option (Grid 11) := box36647_1_gram70_run8Rows.map Grid.ofRows
private theorem box36647_1_gram70_run8_eq : (box36647_1_gram70_run0.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6)) = box36647_1_gram70_run8 := by decide +kernel

private def box36647_1_gram70_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram70_run8.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a96498649164))).map Grid.toRows)
private def box36647_1_gram70_run16 : Option (Grid 11) := box36647_1_gram70_run16Rows.map Grid.ofRows
private theorem box36647_1_gram70_run16_eq : (box36647_1_gram70_run8.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a96498649164)) = box36647_1_gram70_run16 := by decide +kernel

private def box36647_1_gram70_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram70_run16.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a6))).map Grid.toRows)
private def box36647_1_gram70_run24 : Option (Grid 11) := box36647_1_gram70_run24Rows.map Grid.ofRows
private theorem box36647_1_gram70_run24_eq : (box36647_1_gram70_run16.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a6)) = box36647_1_gram70_run24 := by decide +kernel

private def box36647_1_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram70_run24.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a69286708382738792938282103210))).map Grid.toRows)
private def box36647_1_gram70_run32 : Option (Grid 11) := box36647_1_gram70_run32Rows.map Grid.ofRows
private theorem box36647_1_gram70_run32_eq : (box36647_1_gram70_run24.bind (run row36647Orientation.signs 8 0xa2858273856282308720329785a69286708382738792938282103210)) = box36647_1_gram70_run32 := by decide +kernel

private def box36647_1_gram70_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram70_run32.bind (run row36647Orientation.signs 6 0xa28582738562823087203297))).map Grid.toRows)
private def box36647_1_gram70_run40 : Option (Grid 11) := box36647_1_gram70_run40Rows.map Grid.ofRows
private theorem box36647_1_gram70_run40_eq : (box36647_1_gram70_run32.bind (run row36647Orientation.signs 6 0xa28582738562823087203297)) = box36647_1_gram70_run40 := by decide +kernel

private theorem box36647_1_gram70_run : box36647_1_gram68_right.bind (run row36647Orientation.signs 46 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6a465a265216581949164615260525061) = box36647_1_gram70_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6a465a265216581949164615260525061 box36647_1_gram70_run0_eq (run_from_eq row36647Orientation.signs 8 30 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6 box36647_1_gram70_run8_eq (run_from_eq row36647Orientation.signs 8 22 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a96498649164 box36647_1_gram70_run16_eq (run_from_eq row36647Orientation.signs 8 14 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a6 box36647_1_gram70_run24_eq (run_from_eq row36647Orientation.signs 8 6 0xa2858273856282308720329785a69286708382738792938282103210 box36647_1_gram70_run32_eq (box36647_1_gram70_run40_eq)))))

def box36647_1_gram70 : Tree 11 := .close 46 0xa2858273856282308720329785a6928670838273879293828210321082a9928686a1806131208210321092a682a681a6a1658194a984a964986491646152605286a1806150613120321081a6a465a265216581949164615260525061
private theorem box36647_1_gram70_checked : box36647_1_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram68_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram70_run (by decide +kernel)

def box36647_1_gram68 : Tree 11 := .split 13 0x986486a181949864916461523120216561949164615221a66194 5 6 (117323378788146) box36647_1_gram69 box36647_1_gram70
private theorem box36647_1_gram68_checked : box36647_1_gram68.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram64_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram68_run box36647_1_gram68_left_eq box36647_1_gram68_right_eq box36647_1_gram69_checked box36647_1_gram70_checked

def box36647_1_gram64 : Tree 11 := .split 3 0x9154a4517451 4 6 (-169159435637610) box36647_1_gram65 box36647_1_gram68
private theorem box36647_1_gram64_checked : box36647_1_gram64.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram63_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram64_run box36647_1_gram64_left_eq box36647_1_gram64_right_eq box36647_1_gram65_checked box36647_1_gram68_checked

private theorem box36647_1_gram71_run : box36647_1_gram63_right.bind (run row36647Orientation.signs 0 0x0) = box36647_1_gram63_right :=
  run_from_zero row36647Orientation.signs 0 box36647_1_gram63_right

private def box36647_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram63_right 0 0 4 6 (-169159435637610) false).map Grid.toRows)
private def box36647_1_gram71_left : Option (Grid 11) := box36647_1_gram71_leftRows.map Grid.ofRows
private theorem box36647_1_gram71_left_eq : splitChild? row36647Orientation.signs box36647_1_gram63_right 0 0 4 6 (-169159435637610) false = box36647_1_gram71_left := by decide +kernel

private def box36647_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram63_right 0 0 4 6 (-169159435637610) true).map Grid.toRows)
private def box36647_1_gram71_right : Option (Grid 11) := box36647_1_gram71_rightRows.map Grid.ofRows
private theorem box36647_1_gram71_right_eq : splitChild? row36647Orientation.signs box36647_1_gram63_right 0 0 4 6 (-169159435637610) true = box36647_1_gram71_right := by decide +kernel

private def box36647_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram71_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564))).map Grid.toRows)
private def box36647_1_gram72_run0 : Option (Grid 11) := box36647_1_gram72_run0Rows.map Grid.ofRows
private theorem box36647_1_gram72_run0_eq : (box36647_1_gram71_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564)) = box36647_1_gram72_run0 := by decide +kernel

private theorem box36647_1_gram72_run : box36647_1_gram71_left.bind (run row36647Orientation.signs 6 0x619498649154a49686949564) = box36647_1_gram72_run0 :=
  box36647_1_gram72_run0_eq

private def box36647_1_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram72_run0 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram72_left : Option (Grid 11) := box36647_1_gram72_leftRows.map Grid.ofRows
private theorem box36647_1_gram72_left_eq : splitChild? row36647Orientation.signs box36647_1_gram72_run0 0 0 5 6 (117323378788146) false = box36647_1_gram72_left := by decide +kernel

private def box36647_1_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram72_run0 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram72_right : Option (Grid 11) := box36647_1_gram72_rightRows.map Grid.ofRows
private theorem box36647_1_gram72_right_eq : splitChild? row36647Orientation.signs box36647_1_gram72_run0 0 0 5 6 (117323378788146) true = box36647_1_gram72_right := by decide +kernel

private def box36647_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram72_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a4619491546152425185a642a621a6a465a2659564))).map Grid.toRows)
private def box36647_1_gram73_run0 : Option (Grid 11) := box36647_1_gram73_run0Rows.map Grid.ofRows
private theorem box36647_1_gram73_run0_eq : (box36647_1_gram72_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a4619491546152425185a642a621a6a465a2659564)) = box36647_1_gram73_run0 := by decide +kernel

private def box36647_1_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram73_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a461949154))).map Grid.toRows)
private def box36647_1_gram73_run8 : Option (Grid 11) := box36647_1_gram73_run8Rows.map Grid.ofRows
private theorem box36647_1_gram73_run8_eq : (box36647_1_gram73_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a461949154)) = box36647_1_gram73_run8 := by decide +kernel

private def box36647_1_gram73_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram73_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686545061804185a681a6865440515021))).map Grid.toRows)
private def box36647_1_gram73_run16 : Option (Grid 11) := box36647_1_gram73_run16Rows.map Grid.ofRows
private theorem box36647_1_gram73_run16_eq : (box36647_1_gram73_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a686545061804185a681a6865440515021)) = box36647_1_gram73_run16 := by decide +kernel

private def box36647_1_gram73_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram73_run16.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6))).map Grid.toRows)
private def box36647_1_gram73_run24 : Option (Grid 11) := box36647_1_gram73_run24Rows.map Grid.ofRows
private theorem box36647_1_gram73_run24_eq : (box36647_1_gram73_run16.bind (run row36647Orientation.signs 5 0x85a6865485a6865485a6)) = box36647_1_gram73_run24 := by decide +kernel

private theorem box36647_1_gram73_run : box36647_1_gram72_left.bind (run row36647Orientation.signs 29 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a4619491546152425185a642a621a6a465a2659564) = box36647_1_gram73_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a4619491546152425185a642a621a6a465a2659564 box36647_1_gram73_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a461949154 box36647_1_gram73_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x85a6865485a6865485a686545061804185a681a6865440515021 box36647_1_gram73_run16_eq (box36647_1_gram73_run24_eq)))

private def box36647_1_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram73_run24 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram73_left : Option (Grid 11) := box36647_1_gram73_leftRows.map Grid.ofRows
private theorem box36647_1_gram73_left_eq : splitChild? row36647Orientation.signs box36647_1_gram73_run24 0 0 4 5 (26610279301584) false = box36647_1_gram73_left := by decide +kernel

private def box36647_1_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram73_run24 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram73_right : Option (Grid 11) := box36647_1_gram73_rightRows.map Grid.ofRows
private theorem box36647_1_gram73_right_eq : splitChild? row36647Orientation.signs box36647_1_gram73_run24 0 0 4 5 (26610279301584) true = box36647_1_gram73_right := by decide +kernel

private def box36647_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram73_left.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821085a682a642a67495a46586948194956491648654915421548054645242514051))).map Grid.toRows)
private def box36647_1_gram74_run0 : Option (Grid 11) := box36647_1_gram74_run0Rows.map Grid.ofRows
private theorem box36647_1_gram74_run0_eq : (box36647_1_gram73_left.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821085a682a642a67495a46586948194956491648654915421548054645242514051)) = box36647_1_gram74_run0 := by decide +kernel

private def box36647_1_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram74_run0.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821085a682a642a67495a465869481949564))).map Grid.toRows)
private def box36647_1_gram74_run8 : Option (Grid 11) := box36647_1_gram74_run8Rows.map Grid.ofRows
private theorem box36647_1_gram74_run8_eq : (box36647_1_gram74_run0.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821085a682a642a67495a465869481949564)) = box36647_1_gram74_run8 := by decide +kernel

private def box36647_1_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram74_run8.bind (run row36647Orientation.signs 8 0x8054807387427042504240814051502181208210))).map Grid.toRows)
private def box36647_1_gram74_run16 : Option (Grid 11) := box36647_1_gram74_run16Rows.map Grid.ofRows
private theorem box36647_1_gram74_run16_eq : (box36647_1_gram74_run8.bind (run row36647Orientation.signs 8 0x8054807387427042504240814051502181208210)) = box36647_1_gram74_run16 := by decide +kernel

private def box36647_1_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram74_run16.bind (run row36647Orientation.signs 2 0x80548073))).map Grid.toRows)
private def box36647_1_gram74_run24 : Option (Grid 11) := box36647_1_gram74_run24Rows.map Grid.ofRows
private theorem box36647_1_gram74_run24_eq : (box36647_1_gram74_run16.bind (run row36647Orientation.signs 2 0x80548073)) = box36647_1_gram74_run24 := by decide +kernel

private theorem box36647_1_gram74_run : box36647_1_gram73_left.bind (run row36647Orientation.signs 26 0x805480738742704250424081405150218120821085a682a642a67495a46586948194956491648654915421548054645242514051) = box36647_1_gram74_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x805480738742704250424081405150218120821085a682a642a67495a46586948194956491648654915421548054645242514051 box36647_1_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x805480738742704250424081405150218120821085a682a642a67495a465869481949564 box36647_1_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x8054807387427042504240814051502181208210 box36647_1_gram74_run16_eq (box36647_1_gram74_run24_eq)))

def box36647_1_gram74 : Tree 11 := .close 26 0x805480738742704250424081405150218120821085a682a642a67495a46586948194956491648654915421548054645242514051
private theorem box36647_1_gram74_checked : box36647_1_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram73_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram74_run (by decide +kernel)

private def box36647_1_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram73_right.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a642a681a67495a4658694819495649164615464524251))).map Grid.toRows)
private def box36647_1_gram75_run0 : Option (Grid 11) := box36647_1_gram75_run0Rows.map Grid.ofRows
private theorem box36647_1_gram75_run0_eq : (box36647_1_gram73_right.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a642a681a67495a4658694819495649164615464524251)) = box36647_1_gram75_run0 := by decide +kernel

private def box36647_1_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram75_run0.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a642a681a67495))).map Grid.toRows)
private def box36647_1_gram75_run8 : Option (Grid 11) := box36647_1_gram75_run8Rows.map Grid.ofRows
private theorem box36647_1_gram75_run8_eq : (box36647_1_gram75_run0.bind (run row36647Orientation.signs 8 0x80738742704240818021821082a642a681a67495)) = box36647_1_gram75_run8 := by decide +kernel

private def box36647_1_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram75_run8.bind (run row36647Orientation.signs 2 0x80738742))).map Grid.toRows)
private def box36647_1_gram75_run16 : Option (Grid 11) := box36647_1_gram75_run16Rows.map Grid.ofRows
private theorem box36647_1_gram75_run16_eq : (box36647_1_gram75_run8.bind (run row36647Orientation.signs 2 0x80738742)) = box36647_1_gram75_run16 := by decide +kernel

private theorem box36647_1_gram75_run : box36647_1_gram73_right.bind (run row36647Orientation.signs 18 0x80738742704240818021821082a642a681a67495a4658694819495649164615464524251) = box36647_1_gram75_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x80738742704240818021821082a642a681a67495a4658694819495649164615464524251 box36647_1_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x80738742704240818021821082a642a681a67495 box36647_1_gram75_run8_eq (box36647_1_gram75_run16_eq))

def box36647_1_gram75 : Tree 11 := .close 18 0x80738742704240818021821082a642a681a67495a4658694819495649164615464524251
private theorem box36647_1_gram75_checked : box36647_1_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram73_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram75_run (by decide +kernel)

def box36647_1_gram73 : Tree 11 := .split 29 0x85a6865485a6865485a686545061804185a681a686544051502185a6865461542154216586a4619491546152425185a642a621a6a465a2659564 4 5 (26610279301584) box36647_1_gram74 box36647_1_gram75
private theorem box36647_1_gram73_checked : box36647_1_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram73_run box36647_1_gram73_left_eq box36647_1_gram73_right_eq box36647_1_gram74_checked box36647_1_gram75_checked

private def box36647_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram72_right.bind (run row36647Orientation.signs 6 0x426542a621a6a26595645062))).map Grid.toRows)
private def box36647_1_gram76_run0 : Option (Grid 11) := box36647_1_gram76_run0Rows.map Grid.ofRows
private theorem box36647_1_gram76_run0_eq : (box36647_1_gram72_right.bind (run row36647Orientation.signs 6 0x426542a621a6a26595645062)) = box36647_1_gram76_run0 := by decide +kernel

private theorem box36647_1_gram76_run : box36647_1_gram72_right.bind (run row36647Orientation.signs 6 0x426542a621a6a26595645062) = box36647_1_gram76_run0 :=
  box36647_1_gram76_run0_eq

private def box36647_1_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram76_run0 0 0 4 5 (26610279301584) false).map Grid.toRows)
private def box36647_1_gram76_left : Option (Grid 11) := box36647_1_gram76_leftRows.map Grid.ofRows
private theorem box36647_1_gram76_left_eq : splitChild? row36647Orientation.signs box36647_1_gram76_run0 0 0 4 5 (26610279301584) false = box36647_1_gram76_left := by decide +kernel

private def box36647_1_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram76_run0 0 0 4 5 (26610279301584) true).map Grid.toRows)
private def box36647_1_gram76_right : Option (Grid 11) := box36647_1_gram76_rightRows.map Grid.ofRows
private theorem box36647_1_gram76_right_eq : splitChild? row36647Orientation.signs box36647_1_gram76_run0 0 0 4 5 (26610279301584) true = box36647_1_gram76_right := by decide +kernel

private def box36647_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram76_left.bind (run row36647Orientation.signs 8 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152425121a6a46542656194915464524251))).map Grid.toRows)
private def box36647_1_gram77_run0 : Option (Grid 11) := box36647_1_gram77_run0Rows.map Grid.ofRows
private theorem box36647_1_gram77_run0_eq : (box36647_1_gram76_left.bind (run row36647Orientation.signs 8 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152425121a6a46542656194915464524251)) = box36647_1_gram77_run0 := by decide +kernel

private def box36647_1_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram77_run0.bind (run row36647Orientation.signs 8 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152))).map Grid.toRows)
private def box36647_1_gram77_run8 : Option (Grid 11) := box36647_1_gram77_run8Rows.map Grid.ofRows
private theorem box36647_1_gram77_run8_eq : (box36647_1_gram77_run0.bind (run row36647Orientation.signs 8 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152)) = box36647_1_gram77_run8 := by decide +kernel

private def box36647_1_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram77_run8.bind (run row36647Orientation.signs 8 0x50424081812050848254805450614051502185a680658654215461526052506185a6))).map Grid.toRows)
private def box36647_1_gram77_run16 : Option (Grid 11) := box36647_1_gram77_run16Rows.map Grid.ofRows
private theorem box36647_1_gram77_run16_eq : (box36647_1_gram77_run8.bind (run row36647Orientation.signs 8 0x50424081812050848254805450614051502185a680658654215461526052506185a6)) = box36647_1_gram77_run16 := by decide +kernel

private def box36647_1_gram77_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram77_run16.bind (run row36647Orientation.signs 8 0x504240818120508482548054506140515021))).map Grid.toRows)
private def box36647_1_gram77_run24 : Option (Grid 11) := box36647_1_gram77_run24Rows.map Grid.ofRows
private theorem box36647_1_gram77_run24_eq : (box36647_1_gram77_run16.bind (run row36647Orientation.signs 8 0x504240818120508482548054506140515021)) = box36647_1_gram77_run24 := by decide +kernel

private def box36647_1_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram77_run24.bind (run row36647Orientation.signs 1 0x5042))).map Grid.toRows)
private def box36647_1_gram77_run32 : Option (Grid 11) := box36647_1_gram77_run32Rows.map Grid.ofRows
private theorem box36647_1_gram77_run32_eq : (box36647_1_gram77_run24.bind (run row36647Orientation.signs 1 0x5042)) = box36647_1_gram77_run32 := by decide +kernel

private theorem box36647_1_gram77_run : box36647_1_gram76_left.bind (run row36647Orientation.signs 33 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152425121a6a46542656194915464524251) = box36647_1_gram77_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152425121a6a46542656194915464524251 box36647_1_gram77_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152 box36647_1_gram77_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x50424081812050848254805450614051502185a680658654215461526052506185a6 box36647_1_gram77_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x504240818120508482548054506140515021 box36647_1_gram77_run24_eq (box36647_1_gram77_run32_eq))))

def box36647_1_gram77 : Tree 11 := .close 33 0x50424081812050848254805450614051502185a680658654215461526052506185a682a681a6216586a48694619464526152425121a6a46542656194915464524251
private theorem box36647_1_gram77_checked : box36647_1_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram76_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram77_run (by decide +kernel)

private def box36647_1_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram76_right.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a46521656194915464526152425121a64265619495649154645242514051))).map Grid.toRows)
private def box36647_1_gram78_run0 : Option (Grid 11) := box36647_1_gram78_run0Rows.map Grid.ofRows
private theorem box36647_1_gram78_run0_eq : (box36647_1_gram76_right.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a46521656194915464526152425121a64265619495649154645242514051)) = box36647_1_gram78_run0 := by decide +kernel

private def box36647_1_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram78_run0.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a465216561949154645261524251))).map Grid.toRows)
private def box36647_1_gram78_run8 : Option (Grid 11) := box36647_1_gram78_run8Rows.map Grid.ofRows
private theorem box36647_1_gram78_run8_eq : (box36647_1_gram78_run0.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a465216561949154645261524251)) = box36647_1_gram78_run8 := by decide +kernel

private def box36647_1_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram78_run8.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a052))).map Grid.toRows)
private def box36647_1_gram78_run16 : Option (Grid 11) := box36647_1_gram78_run16Rows.map Grid.ofRows
private theorem box36647_1_gram78_run16_eq : (box36647_1_gram78_run8.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a052)) = box36647_1_gram78_run16 := by decide +kernel

private def box36647_1_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram78_run16.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a6))).map Grid.toRows)
private def box36647_1_gram78_run24 : Option (Grid 11) := box36647_1_gram78_run24Rows.map Grid.ofRows
private theorem box36647_1_gram78_run24_eq : (box36647_1_gram78_run16.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a6)) = box36647_1_gram78_run24 := by decide +kernel

private def box36647_1_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram78_run24.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a6))).map Grid.toRows)
private def box36647_1_gram78_run32 : Option (Grid 11) := box36647_1_gram78_run32Rows.map Grid.ofRows
private theorem box36647_1_gram78_run32_eq : (box36647_1_gram78_run24.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a6)) = box36647_1_gram78_run32 := by decide +kernel

private def box36647_1_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram78_run32.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a961))).map Grid.toRows)
private def box36647_1_gram78_run40 : Option (Grid 11) := box36647_1_gram78_run40Rows.map Grid.ofRows
private theorem box36647_1_gram78_run40_eq : (box36647_1_gram78_run32.bind (run row36647Orientation.signs 8 0x40a8a4984085a0654065a084608450849854865460524081a961)) = box36647_1_gram78_run40 := by decide +kernel

private def box36647_1_gram78_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram78_run40.bind (run row36647Orientation.signs 5 0x40a8a4984085a0654065))).map Grid.toRows)
private def box36647_1_gram78_run48 : Option (Grid 11) := box36647_1_gram78_run48Rows.map Grid.ofRows
private theorem box36647_1_gram78_run48_eq : (box36647_1_gram78_run40.bind (run row36647Orientation.signs 5 0x40a8a4984085a0654065)) = box36647_1_gram78_run48 := by decide +kernel

private theorem box36647_1_gram78_run : box36647_1_gram76_right.bind (run row36647Orientation.signs 53 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a46521656194915464526152425121a64265619495649154645242514051) = box36647_1_gram78_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a46521656194915464526152425121a64265619495649154645242514051 box36647_1_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a465216561949154645261524251 box36647_1_gram78_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a052 box36647_1_gram78_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a6 box36647_1_gram78_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a6 box36647_1_gram78_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a4984085a0654065a084608450849854865460524081a961 box36647_1_gram78_run40_eq (box36647_1_gram78_run48_eq))))))

def box36647_1_gram78 : Tree 11 := .close 53 0x40a8a4984085a0654065a084608450849854865460524081a96185a691845084865481548054408185a681a6a1658654615240518041502185a681a6a46586a48694615421546452a0524251a46521656194915464526152425121a64265619495649154645242514051
private theorem box36647_1_gram78_checked : box36647_1_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram76_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram78_run (by decide +kernel)

def box36647_1_gram76 : Tree 11 := .split 6 0x426542a621a6a26595645062 4 5 (26610279301584) box36647_1_gram77 box36647_1_gram78
private theorem box36647_1_gram76_checked : box36647_1_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram72_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram76_run box36647_1_gram76_left_eq box36647_1_gram76_right_eq box36647_1_gram77_checked box36647_1_gram78_checked

def box36647_1_gram72 : Tree 11 := .split 6 0x619498649154a49686949564 5 6 (117323378788146) box36647_1_gram73 box36647_1_gram76
private theorem box36647_1_gram72_checked : box36647_1_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram71_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram72_run box36647_1_gram72_left_eq box36647_1_gram72_right_eq box36647_1_gram73_checked box36647_1_gram76_checked

private def box36647_1_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram71_right.bind (run row36647Orientation.signs 7 0x425121a661949154615242a69564))).map Grid.toRows)
private def box36647_1_gram79_run0 : Option (Grid 11) := box36647_1_gram79_run0Rows.map Grid.ofRows
private theorem box36647_1_gram79_run0_eq : (box36647_1_gram71_right.bind (run row36647Orientation.signs 7 0x425121a661949154615242a69564)) = box36647_1_gram79_run0 := by decide +kernel

private theorem box36647_1_gram79_run : box36647_1_gram71_right.bind (run row36647Orientation.signs 7 0x425121a661949154615242a69564) = box36647_1_gram79_run0 :=
  box36647_1_gram79_run0_eq

private def box36647_1_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram79_run0 0 0 5 6 (117323378788146) false).map Grid.toRows)
private def box36647_1_gram79_left : Option (Grid 11) := box36647_1_gram79_leftRows.map Grid.ofRows
private theorem box36647_1_gram79_left_eq : splitChild? row36647Orientation.signs box36647_1_gram79_run0 0 0 5 6 (117323378788146) false = box36647_1_gram79_left := by decide +kernel

private def box36647_1_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_1_gram79_run0 0 0 5 6 (117323378788146) true).map Grid.toRows)
private def box36647_1_gram79_right : Option (Grid 11) := box36647_1_gram79_rightRows.map Grid.ofRows
private theorem box36647_1_gram79_right_eq : splitChild? row36647Orientation.signs box36647_1_gram79_run0 0 0 5 6 (117323378788146) true = box36647_1_gram79_right := by decide +kernel

private def box36647_1_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram79_left.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_1_gram80_run0 : Option (Grid 11) := box36647_1_gram80_run0Rows.map Grid.ofRows
private theorem box36647_1_gram80_run0_eq : (box36647_1_gram79_left.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_1_gram80_run0 := by decide +kernel

private theorem box36647_1_gram80_run : box36647_1_gram79_left.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_1_gram80_run0 :=
  box36647_1_gram80_run0_eq

def box36647_1_gram80 : Tree 11 := .close 3 0x654161546152
private theorem box36647_1_gram80_checked : box36647_1_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram79_left = true :=
  Tree.checkToFrom_close_eq box36647_1_gram80_run (by decide +kernel)

private def box36647_1_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_1_gram79_right.bind (run row36647Orientation.signs 2 0x65424265))).map Grid.toRows)
private def box36647_1_gram81_run0 : Option (Grid 11) := box36647_1_gram81_run0Rows.map Grid.ofRows
private theorem box36647_1_gram81_run0_eq : (box36647_1_gram79_right.bind (run row36647Orientation.signs 2 0x65424265)) = box36647_1_gram81_run0 := by decide +kernel

private theorem box36647_1_gram81_run : box36647_1_gram79_right.bind (run row36647Orientation.signs 2 0x65424265) = box36647_1_gram81_run0 :=
  box36647_1_gram81_run0_eq

def box36647_1_gram81 : Tree 11 := .close 2 0x65424265
private theorem box36647_1_gram81_checked : box36647_1_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram79_right = true :=
  Tree.checkToFrom_close_eq box36647_1_gram81_run (by decide +kernel)

def box36647_1_gram79 : Tree 11 := .split 7 0x425121a661949154615242a69564 5 6 (117323378788146) box36647_1_gram80 box36647_1_gram81
private theorem box36647_1_gram79_checked : box36647_1_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram71_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram79_run box36647_1_gram79_left_eq box36647_1_gram79_right_eq box36647_1_gram80_checked box36647_1_gram81_checked

def box36647_1_gram71 : Tree 11 := .split 0 0x0 4 6 (-169159435637610) box36647_1_gram72 box36647_1_gram79
private theorem box36647_1_gram71_checked : box36647_1_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram63_right = true :=
  Tree.checkToFrom_split_eq box36647_1_gram71_run box36647_1_gram71_left_eq box36647_1_gram71_right_eq box36647_1_gram72_checked box36647_1_gram79_checked

def box36647_1_gram63 : Tree 11 := .split 2 0x21a5a265 4 5 (13651265089218) box36647_1_gram64 box36647_1_gram71
theorem box36647_1_gram63_checked : box36647_1_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_1_gram62_left = true :=
  Tree.checkToFrom_split_eq box36647_1_gram63_run box36647_1_gram63_left_eq box36647_1_gram63_right_eq box36647_1_gram64_checked box36647_1_gram71_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
