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
private def box36647_4_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram120_left.bind (run row36647Orientation.signs 3 0x615221a5a265))).map Grid.toRows)
private def box36647_4_gram121_run0 : Option (Grid 11) := box36647_4_gram121_run0Rows.map Grid.ofRows
private theorem box36647_4_gram121_run0_eq : (box36647_4_gram120_left.bind (run row36647Orientation.signs 3 0x615221a5a265)) = box36647_4_gram121_run0 := by decide +kernel

private theorem box36647_4_gram121_run : box36647_4_gram120_left.bind (run row36647Orientation.signs 3 0x615221a5a265) = box36647_4_gram121_run0 :=
  box36647_4_gram121_run0_eq

private def box36647_4_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram121_run0 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram121_left : Option (Grid 11) := box36647_4_gram121_leftRows.map Grid.ofRows
private theorem box36647_4_gram121_left_eq : splitChild? row36647Orientation.signs box36647_4_gram121_run0 0 0 4 5 (16944069611682) false = box36647_4_gram121_left := by decide +kernel

private def box36647_4_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram121_run0 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram121_right : Option (Grid 11) := box36647_4_gram121_rightRows.map Grid.ofRows
private theorem box36647_4_gram121_right_eq : splitChild? row36647Orientation.signs box36647_4_gram121_run0 0 0 4 5 (16944069611682) true = box36647_4_gram121_right := by decide +kernel

private def box36647_4_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram121_left.bind (run row36647Orientation.signs 1 0xa451))).map Grid.toRows)
private def box36647_4_gram122_run0 : Option (Grid 11) := box36647_4_gram122_run0Rows.map Grid.ofRows
private theorem box36647_4_gram122_run0_eq : (box36647_4_gram121_left.bind (run row36647Orientation.signs 1 0xa451)) = box36647_4_gram122_run0 := by decide +kernel

private theorem box36647_4_gram122_run : box36647_4_gram121_left.bind (run row36647Orientation.signs 1 0xa451) = box36647_4_gram122_run0 :=
  box36647_4_gram122_run0_eq

private def box36647_4_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram122_run0 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram122_left : Option (Grid 11) := box36647_4_gram122_leftRows.map Grid.ofRows
private theorem box36647_4_gram122_left_eq : splitChild? row36647Orientation.signs box36647_4_gram122_run0 0 0 4 6 (-170735203596236) false = box36647_4_gram122_left := by decide +kernel

private def box36647_4_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram122_run0 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram122_right : Option (Grid 11) := box36647_4_gram122_rightRows.map Grid.ofRows
private theorem box36647_4_gram122_right_eq : splitChild? row36647Orientation.signs box36647_4_gram122_run0 0 0 4 6 (-170735203596236) true = box36647_4_gram122_right := by decide +kernel

private def box36647_4_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram122_left.bind (run row36647Orientation.signs 3 0x82a642a68694))).map Grid.toRows)
private def box36647_4_gram123_run0 : Option (Grid 11) := box36647_4_gram123_run0Rows.map Grid.ofRows
private theorem box36647_4_gram123_run0_eq : (box36647_4_gram122_left.bind (run row36647Orientation.signs 3 0x82a642a68694)) = box36647_4_gram123_run0 := by decide +kernel

private theorem box36647_4_gram123_run : box36647_4_gram122_left.bind (run row36647Orientation.signs 3 0x82a642a68694) = box36647_4_gram123_run0 :=
  box36647_4_gram123_run0_eq

private def box36647_4_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram123_run0 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram123_left : Option (Grid 11) := box36647_4_gram123_leftRows.map Grid.ofRows
private theorem box36647_4_gram123_left_eq : splitChild? row36647Orientation.signs box36647_4_gram123_run0 0 0 4 5 (4128141779636) false = box36647_4_gram123_left := by decide +kernel

private def box36647_4_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram123_run0 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram123_right : Option (Grid 11) := box36647_4_gram123_rightRows.map Grid.ofRows
private theorem box36647_4_gram123_right_eq : splitChild? row36647Orientation.signs box36647_4_gram123_run0 0 0 4 5 (4128141779636) true = box36647_4_gram123_right := by decide +kernel

private def box36647_4_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram123_left.bind (run row36647Orientation.signs 7 0x85a686a45062a465605240515041))).map Grid.toRows)
private def box36647_4_gram124_run0 : Option (Grid 11) := box36647_4_gram124_run0Rows.map Grid.ofRows
private theorem box36647_4_gram124_run0_eq : (box36647_4_gram123_left.bind (run row36647Orientation.signs 7 0x85a686a45062a465605240515041)) = box36647_4_gram124_run0 := by decide +kernel

private theorem box36647_4_gram124_run : box36647_4_gram123_left.bind (run row36647Orientation.signs 7 0x85a686a45062a465605240515041) = box36647_4_gram124_run0 :=
  box36647_4_gram124_run0_eq

private def box36647_4_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram124_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram124_left : Option (Grid 11) := box36647_4_gram124_leftRows.map Grid.ofRows
private theorem box36647_4_gram124_left_eq : splitChild? row36647Orientation.signs box36647_4_gram124_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram124_left := by decide +kernel

private def box36647_4_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram124_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram124_right : Option (Grid 11) := box36647_4_gram124_rightRows.map Grid.ofRows
private theorem box36647_4_gram124_right_eq : splitChild? row36647Orientation.signs box36647_4_gram124_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram124_right := by decide +kernel

private def box36647_4_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram124_left.bind (run row36647Orientation.signs 8 0x6085508485648654865280526052821085a681a650868194619450848654825491542154805485a642658065869495648654))).map Grid.toRows)
private def box36647_4_gram125_run0 : Option (Grid 11) := box36647_4_gram125_run0Rows.map Grid.ofRows
private theorem box36647_4_gram125_run0_eq : (box36647_4_gram124_left.bind (run row36647Orientation.signs 8 0x6085508485648654865280526052821085a681a650868194619450848654825491542154805485a642658065869495648654)) = box36647_4_gram125_run0 := by decide +kernel

private def box36647_4_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram125_run0.bind (run row36647Orientation.signs 8 0x6085508485648654865280526052821085a681a65086819461945084865482549154))).map Grid.toRows)
private def box36647_4_gram125_run8 : Option (Grid 11) := box36647_4_gram125_run8Rows.map Grid.ofRows
private theorem box36647_4_gram125_run8_eq : (box36647_4_gram125_run0.bind (run row36647Orientation.signs 8 0x6085508485648654865280526052821085a681a65086819461945084865482549154)) = box36647_4_gram125_run8 := by decide +kernel

private def box36647_4_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram125_run8.bind (run row36647Orientation.signs 8 0x6085508485648654865280526052821085a6))).map Grid.toRows)
private def box36647_4_gram125_run16 : Option (Grid 11) := box36647_4_gram125_run16Rows.map Grid.ofRows
private theorem box36647_4_gram125_run16_eq : (box36647_4_gram125_run8.bind (run row36647Orientation.signs 8 0x6085508485648654865280526052821085a6)) = box36647_4_gram125_run16 := by decide +kernel

private def box36647_4_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram125_run16.bind (run row36647Orientation.signs 1 0x6085))).map Grid.toRows)
private def box36647_4_gram125_run24 : Option (Grid 11) := box36647_4_gram125_run24Rows.map Grid.ofRows
private theorem box36647_4_gram125_run24_eq : (box36647_4_gram125_run16.bind (run row36647Orientation.signs 1 0x6085)) = box36647_4_gram125_run24 := by decide +kernel

private theorem box36647_4_gram125_run : box36647_4_gram124_left.bind (run row36647Orientation.signs 25 0x6085508485648654865280526052821085a681a650868194619450848654825491542154805485a642658065869495648654) = box36647_4_gram125_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x6085508485648654865280526052821085a681a650868194619450848654825491542154805485a642658065869495648654 box36647_4_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x6085508485648654865280526052821085a681a65086819461945084865482549154 box36647_4_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x6085508485648654865280526052821085a6 box36647_4_gram125_run16_eq (box36647_4_gram125_run24_eq)))

def box36647_4_gram125 : Tree 11 := .close 25 0x6085508485648654865280526052821085a681a650868194619450848654825491542154805485a642658065869495648654
private theorem box36647_4_gram125_checked : box36647_4_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram124_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram125_run (by decide +kernel)

private def box36647_4_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram124_right.bind (run row36647Orientation.signs 8 0x865465828652821085a6819486548254915481542154805485a64265806595648654))).map Grid.toRows)
private def box36647_4_gram126_run0 : Option (Grid 11) := box36647_4_gram126_run0Rows.map Grid.ofRows
private theorem box36647_4_gram126_run0_eq : (box36647_4_gram124_right.bind (run row36647Orientation.signs 8 0x865465828652821085a6819486548254915481542154805485a64265806595648654)) = box36647_4_gram126_run0 := by decide +kernel

private def box36647_4_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram126_run0.bind (run row36647Orientation.signs 8 0x865465828652821085a68194865482549154))).map Grid.toRows)
private def box36647_4_gram126_run8 : Option (Grid 11) := box36647_4_gram126_run8Rows.map Grid.ofRows
private theorem box36647_4_gram126_run8_eq : (box36647_4_gram126_run0.bind (run row36647Orientation.signs 8 0x865465828652821085a68194865482549154)) = box36647_4_gram126_run8 := by decide +kernel

private def box36647_4_gram126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram126_run8.bind (run row36647Orientation.signs 1 0x8654))).map Grid.toRows)
private def box36647_4_gram126_run16 : Option (Grid 11) := box36647_4_gram126_run16Rows.map Grid.ofRows
private theorem box36647_4_gram126_run16_eq : (box36647_4_gram126_run8.bind (run row36647Orientation.signs 1 0x8654)) = box36647_4_gram126_run16 := by decide +kernel

private theorem box36647_4_gram126_run : box36647_4_gram124_right.bind (run row36647Orientation.signs 17 0x865465828652821085a6819486548254915481542154805485a64265806595648654) = box36647_4_gram126_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x865465828652821085a6819486548254915481542154805485a64265806595648654 box36647_4_gram126_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x865465828652821085a68194865482549154 box36647_4_gram126_run8_eq (box36647_4_gram126_run16_eq))

def box36647_4_gram126 : Tree 11 := .close 17 0x865465828652821085a6819486548254915481542154805485a64265806595648654
private theorem box36647_4_gram126_checked : box36647_4_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram124_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram126_run (by decide +kernel)

def box36647_4_gram124 : Tree 11 := .split 7 0x85a686a45062a465605240515041 4 6 (-183551131428282) box36647_4_gram125 box36647_4_gram126
private theorem box36647_4_gram124_checked : box36647_4_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram123_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram124_run box36647_4_gram124_left_eq box36647_4_gram124_right_eq box36647_4_gram125_checked box36647_4_gram126_checked

private def box36647_4_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram123_right.bind (run row36647Orientation.signs 6 0x405142a6a465506260525041))).map Grid.toRows)
private def box36647_4_gram127_run0 : Option (Grid 11) := box36647_4_gram127_run0Rows.map Grid.ofRows
private theorem box36647_4_gram127_run0_eq : (box36647_4_gram123_right.bind (run row36647Orientation.signs 6 0x405142a6a465506260525041)) = box36647_4_gram127_run0 := by decide +kernel

private theorem box36647_4_gram127_run : box36647_4_gram123_right.bind (run row36647Orientation.signs 6 0x405142a6a465506260525041) = box36647_4_gram127_run0 :=
  box36647_4_gram127_run0_eq

private def box36647_4_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram127_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram127_left : Option (Grid 11) := box36647_4_gram127_leftRows.map Grid.ofRows
private theorem box36647_4_gram127_left_eq : splitChild? row36647Orientation.signs box36647_4_gram127_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram127_left := by decide +kernel

private def box36647_4_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram127_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram127_right : Option (Grid 11) := box36647_4_gram127_rightRows.map Grid.ofRows
private theorem box36647_4_gram127_right_eq : splitChild? row36647Orientation.signs box36647_4_gram127_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram127_right := by decide +kernel

private def box36647_4_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram127_left.bind (run row36647Orientation.signs 8 0x86a9985485a686a96194a9649854915485a6a46586949564))).map Grid.toRows)
private def box36647_4_gram128_run0 : Option (Grid 11) := box36647_4_gram128_run0Rows.map Grid.ofRows
private theorem box36647_4_gram128_run0_eq : (box36647_4_gram127_left.bind (run row36647Orientation.signs 8 0x86a9985485a686a96194a9649854915485a6a46586949564)) = box36647_4_gram128_run0 := by decide +kernel

private def box36647_4_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram128_run0.bind (run row36647Orientation.signs 4 0x86a9985485a686a9))).map Grid.toRows)
private def box36647_4_gram128_run8 : Option (Grid 11) := box36647_4_gram128_run8Rows.map Grid.ofRows
private theorem box36647_4_gram128_run8_eq : (box36647_4_gram128_run0.bind (run row36647Orientation.signs 4 0x86a9985485a686a9)) = box36647_4_gram128_run8 := by decide +kernel

private theorem box36647_4_gram128_run : box36647_4_gram127_left.bind (run row36647Orientation.signs 12 0x86a9985485a686a96194a9649854915485a6a46586949564) = box36647_4_gram128_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x86a9985485a686a96194a9649854915485a6a46586949564 box36647_4_gram128_run0_eq (box36647_4_gram128_run8_eq)

private def box36647_4_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram128_run8 0 0 5 6 (157919275764189) false).map Grid.toRows)
private def box36647_4_gram128_left : Option (Grid 11) := box36647_4_gram128_leftRows.map Grid.ofRows
private theorem box36647_4_gram128_left_eq : splitChild? row36647Orientation.signs box36647_4_gram128_run8 0 0 5 6 (157919275764189) false = box36647_4_gram128_left := by decide +kernel

private def box36647_4_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram128_run8 0 0 5 6 (157919275764189) true).map Grid.toRows)
private def box36647_4_gram128_right : Option (Grid 11) := box36647_4_gram128_rightRows.map Grid.ofRows
private theorem box36647_4_gram128_right_eq : splitChild? row36647Orientation.signs box36647_4_gram128_run8 0 0 5 6 (157919275764189) true = box36647_4_gram128_right := by decide +kernel

private def box36647_4_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram128_left.bind (run row36647Orientation.signs 8 0x1054504240818120821081a68254805485a621a6a265426580658654))).map Grid.toRows)
private def box36647_4_gram129_run0 : Option (Grid 11) := box36647_4_gram129_run0Rows.map Grid.ofRows
private theorem box36647_4_gram129_run0_eq : (box36647_4_gram128_left.bind (run row36647Orientation.signs 8 0x1054504240818120821081a68254805485a621a6a265426580658654)) = box36647_4_gram129_run0 := by decide +kernel

private def box36647_4_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram129_run0.bind (run row36647Orientation.signs 6 0x1054504240818120821081a6))).map Grid.toRows)
private def box36647_4_gram129_run8 : Option (Grid 11) := box36647_4_gram129_run8Rows.map Grid.ofRows
private theorem box36647_4_gram129_run8_eq : (box36647_4_gram129_run0.bind (run row36647Orientation.signs 6 0x1054504240818120821081a6)) = box36647_4_gram129_run8 := by decide +kernel

private theorem box36647_4_gram129_run : box36647_4_gram128_left.bind (run row36647Orientation.signs 14 0x1054504240818120821081a68254805485a621a6a265426580658654) = box36647_4_gram129_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x1054504240818120821081a68254805485a621a6a265426580658654 box36647_4_gram129_run0_eq (box36647_4_gram129_run8_eq)

def box36647_4_gram129 : Tree 11 := .close 14 0x1054504240818120821081a68254805485a621a6a265426580658654
private theorem box36647_4_gram129_checked : box36647_4_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram128_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram129_run (by decide +kernel)

private def box36647_4_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram128_right.bind (run row36647Orientation.signs 8 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a681a686a5a465a2654265956461545062))).map Grid.toRows)
private def box36647_4_gram130_run0 : Option (Grid 11) := box36647_4_gram130_run0Rows.map Grid.ofRows
private theorem box36647_4_gram130_run0_eq : (box36647_4_gram128_right.bind (run row36647Orientation.signs 8 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a681a686a5a465a2654265956461545062)) = box36647_4_gram130_run0 := by decide +kernel

private def box36647_4_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram130_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a6))).map Grid.toRows)
private def box36647_4_gram130_run8 : Option (Grid 11) := box36647_4_gram130_run8Rows.map Grid.ofRows
private theorem box36647_4_gram130_run8_eq : (box36647_4_gram130_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a6)) = box36647_4_gram130_run8 := by decide +kernel

private def box36647_4_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram130_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084a0526052504240818120821082a981a621a6))).map Grid.toRows)
private def box36647_4_gram130_run16 : Option (Grid 11) := box36647_4_gram130_run16Rows.map Grid.ofRows
private theorem box36647_4_gram130_run16_eq : (box36647_4_gram130_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084a0526052504240818120821082a981a621a6)) = box36647_4_gram130_run16 := by decide +kernel

private def box36647_4_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram130_run16.bind (run row36647Orientation.signs 4 0x40a8a065a084a052))).map Grid.toRows)
private def box36647_4_gram130_run24 : Option (Grid 11) := box36647_4_gram130_run24Rows.map Grid.ofRows
private theorem box36647_4_gram130_run24_eq : (box36647_4_gram130_run16.bind (run row36647Orientation.signs 4 0x40a8a065a084a052)) = box36647_4_gram130_run24 := by decide +kernel

private theorem box36647_4_gram130_run : box36647_4_gram128_right.bind (run row36647Orientation.signs 28 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a681a686a5a465a2654265956461545062) = box36647_4_gram130_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a681a686a5a465a2654265956461545062 box36647_4_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a6 box36647_4_gram130_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a065a084a0526052504240818120821082a981a621a6 box36647_4_gram130_run16_eq (box36647_4_gram130_run24_eq)))

def box36647_4_gram130 : Tree 11 := .close 28 0x40a8a065a084a0526052504240818120821082a981a621a66194a9649854915480544051804185a681a686a5a465a2654265956461545062
private theorem box36647_4_gram130_checked : box36647_4_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram128_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram130_run (by decide +kernel)

def box36647_4_gram128 : Tree 11 := .split 12 0x86a9985485a686a96194a9649854915485a6a46586949564 5 6 (157919275764189) box36647_4_gram129 box36647_4_gram130
private theorem box36647_4_gram128_checked : box36647_4_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram127_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram128_run box36647_4_gram128_left_eq box36647_4_gram128_right_eq box36647_4_gram129_checked box36647_4_gram130_checked

private def box36647_4_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram127_right.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a6216586546152425185a621a686a461949154a46542659564))).map Grid.toRows)
private def box36647_4_gram131_run0 : Option (Grid 11) := box36647_4_gram131_run0Rows.map Grid.ofRows
private theorem box36647_4_gram131_run0_eq : (box36647_4_gram127_right.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a6216586546152425185a621a686a461949154a46542659564)) = box36647_4_gram131_run0 := by decide +kernel

private def box36647_4_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram131_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a62165865461524251))).map Grid.toRows)
private def box36647_4_gram131_run8 : Option (Grid 11) := box36647_4_gram131_run8Rows.map Grid.ofRows
private theorem box36647_4_gram131_run8_eq : (box36647_4_gram131_run0.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a62165865461524251)) = box36647_4_gram131_run8 := by decide +kernel

private def box36647_4_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram131_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a6))).map Grid.toRows)
private def box36647_4_gram131_run16 : Option (Grid 11) := box36647_4_gram131_run16Rows.map Grid.ofRows
private theorem box36647_4_gram131_run16_eq : (box36647_4_gram131_run8.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a6)) = box36647_4_gram131_run16 := by decide +kernel

private def box36647_4_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram131_run16.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a6865482548054))).map Grid.toRows)
private def box36647_4_gram131_run24 : Option (Grid 11) := box36647_4_gram131_run24Rows.map Grid.ofRows
private theorem box36647_4_gram131_run24_eq : (box36647_4_gram131_run16.bind (run row36647Orientation.signs 8 0x40a8a065a084a0525042408180418120821081a6865482548054)) = box36647_4_gram131_run24 := by decide +kernel

private def box36647_4_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram131_run24.bind (run row36647Orientation.signs 5 0x40a8a065a084a0525042))).map Grid.toRows)
private def box36647_4_gram131_run32 : Option (Grid 11) := box36647_4_gram131_run32Rows.map Grid.ofRows
private theorem box36647_4_gram131_run32_eq : (box36647_4_gram131_run24.bind (run row36647Orientation.signs 5 0x40a8a065a084a0525042)) = box36647_4_gram131_run32 := by decide +kernel

private theorem box36647_4_gram131_run : box36647_4_gram127_right.bind (run row36647Orientation.signs 37 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a6216586546152425185a621a686a461949154a46542659564) = box36647_4_gram131_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a6216586546152425185a621a686a461949154a46542659564 box36647_4_gram131_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a62165865461524251 box36647_4_gram131_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a6 box36647_4_gram131_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a065a084a0525042408180418120821081a6865482548054 box36647_4_gram131_run24_eq (box36647_4_gram131_run32_eq))))

def box36647_4_gram131 : Tree 11 := .close 37 0x40a8a065a084a0525042408180418120821081a686548254805485a6865485a6865485a68654804185a681a68654615285a6216586546152425185a621a686a461949154a46542659564
private theorem box36647_4_gram131_checked : box36647_4_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram127_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram131_run (by decide +kernel)

def box36647_4_gram127 : Tree 11 := .split 6 0x405142a6a465506260525041 4 6 (-183551131428282) box36647_4_gram128 box36647_4_gram131
private theorem box36647_4_gram127_checked : box36647_4_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram123_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram127_run box36647_4_gram127_left_eq box36647_4_gram127_right_eq box36647_4_gram128_checked box36647_4_gram131_checked

def box36647_4_gram123 : Tree 11 := .split 3 0x82a642a68694 4 5 (4128141779636) box36647_4_gram124 box36647_4_gram127
private theorem box36647_4_gram123_checked : box36647_4_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram122_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram123_run box36647_4_gram123_left_eq box36647_4_gram123_right_eq box36647_4_gram124_checked box36647_4_gram127_checked

private def box36647_4_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram122_right.bind (run row36647Orientation.signs 6 0x215482a6426542a698649564))).map Grid.toRows)
private def box36647_4_gram132_run0 : Option (Grid 11) := box36647_4_gram132_run0Rows.map Grid.ofRows
private theorem box36647_4_gram132_run0_eq : (box36647_4_gram122_right.bind (run row36647Orientation.signs 6 0x215482a6426542a698649564)) = box36647_4_gram132_run0 := by decide +kernel

private theorem box36647_4_gram132_run : box36647_4_gram122_right.bind (run row36647Orientation.signs 6 0x215482a6426542a698649564) = box36647_4_gram132_run0 :=
  box36647_4_gram132_run0_eq

private def box36647_4_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram132_run0 0 0 4 5 (4128141779636) false).map Grid.toRows)
private def box36647_4_gram132_left : Option (Grid 11) := box36647_4_gram132_leftRows.map Grid.ofRows
private theorem box36647_4_gram132_left_eq : splitChild? row36647Orientation.signs box36647_4_gram132_run0 0 0 4 5 (4128141779636) false = box36647_4_gram132_left := by decide +kernel

private def box36647_4_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram132_run0 0 0 4 5 (4128141779636) true).map Grid.toRows)
private def box36647_4_gram132_right : Option (Grid 11) := box36647_4_gram132_rightRows.map Grid.ofRows
private theorem box36647_4_gram132_right_eq : splitChild? row36647Orientation.signs box36647_4_gram132_run0 0 0 4 5 (4128141779636) true = box36647_4_gram132_right := by decide +kernel

private def box36647_4_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram132_left.bind (run row36647Orientation.signs 8 0x90414052a0614210a084809686a491546152605240529041a465426561949564915421545062a05260524052425140515041))).map Grid.toRows)
private def box36647_4_gram133_run0 : Option (Grid 11) := box36647_4_gram133_run0Rows.map Grid.ofRows
private theorem box36647_4_gram133_run0_eq : (box36647_4_gram132_left.bind (run row36647Orientation.signs 8 0x90414052a0614210a084809686a491546152605240529041a465426561949564915421545062a05260524052425140515041)) = box36647_4_gram133_run0 := by decide +kernel

private def box36647_4_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram133_run0.bind (run row36647Orientation.signs 8 0x90414052a0614210a084809686a491546152605240529041a4654265619495649154))).map Grid.toRows)
private def box36647_4_gram133_run8 : Option (Grid 11) := box36647_4_gram133_run8Rows.map Grid.ofRows
private theorem box36647_4_gram133_run8_eq : (box36647_4_gram133_run0.bind (run row36647Orientation.signs 8 0x90414052a0614210a084809686a491546152605240529041a4654265619495649154)) = box36647_4_gram133_run8 := by decide +kernel

private def box36647_4_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram133_run8.bind (run row36647Orientation.signs 8 0x90414052a0614210a084809686a491546152))).map Grid.toRows)
private def box36647_4_gram133_run16 : Option (Grid 11) := box36647_4_gram133_run16Rows.map Grid.ofRows
private theorem box36647_4_gram133_run16_eq : (box36647_4_gram133_run8.bind (run row36647Orientation.signs 8 0x90414052a0614210a084809686a491546152)) = box36647_4_gram133_run16 := by decide +kernel

private def box36647_4_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram133_run16.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_4_gram133_run24 : Option (Grid 11) := box36647_4_gram133_run24Rows.map Grid.ofRows
private theorem box36647_4_gram133_run24_eq : (box36647_4_gram133_run16.bind (run row36647Orientation.signs 1 0x9041)) = box36647_4_gram133_run24 := by decide +kernel

private theorem box36647_4_gram133_run : box36647_4_gram132_left.bind (run row36647Orientation.signs 25 0x90414052a0614210a084809686a491546152605240529041a465426561949564915421545062a05260524052425140515041) = box36647_4_gram133_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x90414052a0614210a084809686a491546152605240529041a465426561949564915421545062a05260524052425140515041 box36647_4_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x90414052a0614210a084809686a491546152605240529041a4654265619495649154 box36647_4_gram133_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x90414052a0614210a084809686a491546152 box36647_4_gram133_run16_eq (box36647_4_gram133_run24_eq)))

private def box36647_4_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram133_run24 0 0 4 6 (-157919275764190) false).map Grid.toRows)
private def box36647_4_gram133_left : Option (Grid 11) := box36647_4_gram133_leftRows.map Grid.ofRows
private theorem box36647_4_gram133_left_eq : splitChild? row36647Orientation.signs box36647_4_gram133_run24 0 0 4 6 (-157919275764190) false = box36647_4_gram133_left := by decide +kernel

private def box36647_4_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram133_run24 0 0 4 6 (-157919275764190) true).map Grid.toRows)
private def box36647_4_gram133_right : Option (Grid 11) := box36647_4_gram133_rightRows.map Grid.ofRows
private theorem box36647_4_gram133_right_eq : splitChild? row36647Orientation.signs box36647_4_gram133_run24 0 0 4 6 (-157919275764190) true = box36647_4_gram133_right := by decide +kernel

private def box36647_4_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram133_left.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421040a885a681a68194865482549154805482a985a6809686a486946194a9649564))).map Grid.toRows)
private def box36647_4_gram134_run0 : Option (Grid 11) := box36647_4_gram134_run0Rows.map Grid.ofRows
private theorem box36647_4_gram134_run0_eq : (box36647_4_gram133_left.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421040a885a681a68194865482549154805482a985a6809686a486946194a9649564)) = box36647_4_gram134_run0 := by decide +kernel

private def box36647_4_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram134_run0.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421040a885a681a681948654825491548054))).map Grid.toRows)
private def box36647_4_gram134_run8 : Option (Grid 11) := box36647_4_gram134_run8Rows.map Grid.ofRows
private theorem box36647_4_gram134_run8_eq : (box36647_4_gram134_run0.bind (run row36647Orientation.signs 8 0xa28686a582a5865285428210421040a885a681a681948654825491548054)) = box36647_4_gram134_run8 := by decide +kernel

private def box36647_4_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram134_run8.bind (run row36647Orientation.signs 7 0xa28686a582a58652854282104210))).map Grid.toRows)
private def box36647_4_gram134_run16 : Option (Grid 11) := box36647_4_gram134_run16Rows.map Grid.ofRows
private theorem box36647_4_gram134_run16_eq : (box36647_4_gram134_run8.bind (run row36647Orientation.signs 7 0xa28686a582a58652854282104210)) = box36647_4_gram134_run16 := by decide +kernel

private theorem box36647_4_gram134_run : box36647_4_gram133_left.bind (run row36647Orientation.signs 23 0xa28686a582a5865285428210421040a885a681a68194865482549154805482a985a6809686a486946194a9649564) = box36647_4_gram134_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa28686a582a5865285428210421040a885a681a68194865482549154805482a985a6809686a486946194a9649564 box36647_4_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa28686a582a5865285428210421040a885a681a681948654825491548054 box36647_4_gram134_run8_eq (box36647_4_gram134_run16_eq))

def box36647_4_gram134 : Tree 11 := .close 23 0xa28686a582a5865285428210421040a885a681a68194865482549154805482a985a6809686a486946194a9649564
private theorem box36647_4_gram134_checked : box36647_4_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram133_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram134_run (by decide +kernel)

private def box36647_4_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram133_right.bind (run row36647Orientation.signs 8 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265216586a481946194a964986495649164))).map Grid.toRows)
private def box36647_4_gram135_run0 : Option (Grid 11) := box36647_4_gram135_run0Rows.map Grid.ofRows
private theorem box36647_4_gram135_run0_eq : (box36647_4_gram133_right.bind (run row36647Orientation.signs 8 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265216586a481946194a964986495649164)) = box36647_4_gram135_run0 := by decide +kernel

private def box36647_4_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram135_run0.bind (run row36647Orientation.signs 8 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265))).map Grid.toRows)
private def box36647_4_gram135_run8 : Option (Grid 11) := box36647_4_gram135_run8Rows.map Grid.ofRows
private theorem box36647_4_gram135_run8_eq : (box36647_4_gram135_run0.bind (run row36647Orientation.signs 8 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265)) = box36647_4_gram135_run8 := by decide +kernel

private def box36647_4_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram135_run8.bind (run row36647Orientation.signs 8 0xa210a098a084a96498549054805485425042904182104210))).map Grid.toRows)
private def box36647_4_gram135_run16 : Option (Grid 11) := box36647_4_gram135_run16Rows.map Grid.ofRows
private theorem box36647_4_gram135_run16_eq : (box36647_4_gram135_run8.bind (run row36647Orientation.signs 8 0xa210a098a084a96498549054805485425042904182104210)) = box36647_4_gram135_run16 := by decide +kernel

private def box36647_4_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram135_run16.bind (run row36647Orientation.signs 4 0xa210a098a084a964))).map Grid.toRows)
private def box36647_4_gram135_run24 : Option (Grid 11) := box36647_4_gram135_run24Rows.map Grid.ofRows
private theorem box36647_4_gram135_run24_eq : (box36647_4_gram135_run16.bind (run row36647Orientation.signs 4 0xa210a098a084a964)) = box36647_4_gram135_run24 := by decide +kernel

private theorem box36647_4_gram135_run : box36647_4_gram133_right.bind (run row36647Orientation.signs 28 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265216586a481946194a964986495649164) = box36647_4_gram135_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265216586a481946194a964986495649164 box36647_4_gram135_run0_eq (run_from_eq row36647Orientation.signs 8 12 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265 box36647_4_gram135_run8_eq (run_from_eq row36647Orientation.signs 8 4 0xa210a098a084a96498549054805485425042904182104210 box36647_4_gram135_run16_eq (box36647_4_gram135_run24_eq)))

def box36647_4_gram135 : Tree 11 := .close 28 0xa210a098a084a9649854905480548542504290418210421085a982a981a940a885a68096a4654265216586a481946194a964986495649164
private theorem box36647_4_gram135_checked : box36647_4_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram133_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram135_run (by decide +kernel)

def box36647_4_gram133 : Tree 11 := .split 25 0x90414052a0614210a084809686a491546152605240529041a465426561949564915421545062a05260524052425140515041 4 6 (-157919275764190) box36647_4_gram134 box36647_4_gram135
private theorem box36647_4_gram133_checked : box36647_4_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram132_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram133_run box36647_4_gram133_left_eq box36647_4_gram133_right_eq box36647_4_gram134_checked box36647_4_gram135_checked

private def box36647_4_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram132_right.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6a4654265619495649154645242515041))).map Grid.toRows)
private def box36647_4_gram136_run0 : Option (Grid 11) := box36647_4_gram136_run0Rows.map Grid.ofRows
private theorem box36647_4_gram136_run0_eq : (box36647_4_gram132_right.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6a4654265619495649154645242515041)) = box36647_4_gram136_run0 := by decide +kernel

private def box36647_4_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram136_run0.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6))).map Grid.toRows)
private def box36647_4_gram136_run8 : Option (Grid 11) := box36647_4_gram136_run8Rows.map Grid.ofRows
private theorem box36647_4_gram136_run8_eq : (box36647_4_gram136_run0.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6)) = box36647_4_gram136_run8 := by decide +kernel

private def box36647_4_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram136_run8.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a62165))).map Grid.toRows)
private def box36647_4_gram136_run16 : Option (Grid 11) := box36647_4_gram136_run16Rows.map Grid.ofRows
private theorem box36647_4_gram136_run16_eq : (box36647_4_gram136_run8.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a62165)) = box36647_4_gram136_run16 := by decide +kernel

private def box36647_4_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram136_run16.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a9649564916498548654925461542154))).map Grid.toRows)
private def box36647_4_gram136_run24 : Option (Grid 11) := box36647_4_gram136_run24Rows.map Grid.ofRows
private theorem box36647_4_gram136_run24_eq : (box36647_4_gram136_run16.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a9649564916498548654925461542154)) = box36647_4_gram136_run24 := by decide +kernel

private def box36647_4_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram136_run24.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194))).map Grid.toRows)
private def box36647_4_gram136_run32 : Option (Grid 11) := box36647_4_gram136_run32Rows.map Grid.ofRows
private theorem box36647_4_gram136_run32_eq : (box36647_4_gram136_run24.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194)) = box36647_4_gram136_run32 := by decide +kernel

private def box36647_4_gram136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram136_run32.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a6))).map Grid.toRows)
private def box36647_4_gram136_run40 : Option (Grid 11) := box36647_4_gram136_run40Rows.map Grid.ofRows
private theorem box36647_4_gram136_run40_eq : (box36647_4_gram136_run32.bind (run row36647Orientation.signs 8 0x805480738742704250424081405150218120821082a985a681a6)) = box36647_4_gram136_run40 := by decide +kernel

private def box36647_4_gram136_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram136_run40.bind (run row36647Orientation.signs 5 0x80548073874270425042))).map Grid.toRows)
private def box36647_4_gram136_run48 : Option (Grid 11) := box36647_4_gram136_run48Rows.map Grid.ofRows
private theorem box36647_4_gram136_run48_eq : (box36647_4_gram136_run40.bind (run row36647Orientation.signs 5 0x80548073874270425042)) = box36647_4_gram136_run48 := by decide +kernel

private theorem box36647_4_gram136_run : box36647_4_gram132_right.bind (run row36647Orientation.signs 53 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6a4654265619495649154645242515041) = box36647_4_gram136_run48 :=
  run_from_eq row36647Orientation.signs 8 45 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6a4654265619495649154645242515041 box36647_4_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 37 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6 box36647_4_gram136_run8_eq (run_from_eq row36647Orientation.signs 8 29 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a62165 box36647_4_gram136_run16_eq (run_from_eq row36647Orientation.signs 8 21 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a9649564916498548654925461542154 box36647_4_gram136_run24_eq (run_from_eq row36647Orientation.signs 8 13 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194 box36647_4_gram136_run32_eq (run_from_eq row36647Orientation.signs 8 5 0x805480738742704250424081405150218120821082a985a681a6 box36647_4_gram136_run40_eq (box36647_4_gram136_run48_eq))))))

def box36647_4_gram136 : Tree 11 := .close 53 0x805480738742704250424081405150218120821082a985a681a67495a2654265a1658065869485948194a964956491649854865492546154215464526152605265425042425185a6216586a486946194956491546452425121a6a4654265619495649154645242515041
private theorem box36647_4_gram136_checked : box36647_4_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram132_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram136_run (by decide +kernel)

def box36647_4_gram132 : Tree 11 := .split 6 0x215482a6426542a698649564 4 5 (4128141779636) box36647_4_gram133 box36647_4_gram136
private theorem box36647_4_gram132_checked : box36647_4_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram122_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram132_run box36647_4_gram132_left_eq box36647_4_gram132_right_eq box36647_4_gram133_checked box36647_4_gram136_checked

def box36647_4_gram122 : Tree 11 := .split 1 0xa451 4 6 (-170735203596236) box36647_4_gram123 box36647_4_gram132
private theorem box36647_4_gram122_checked : box36647_4_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram121_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram122_run box36647_4_gram122_left_eq box36647_4_gram122_right_eq box36647_4_gram123_checked box36647_4_gram132_checked

private theorem box36647_4_gram137_run : box36647_4_gram121_right.bind (run row36647Orientation.signs 0 0x0) = box36647_4_gram121_right :=
  run_from_zero row36647Orientation.signs 0 box36647_4_gram121_right

private def box36647_4_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram121_right 0 0 4 6 (-170735203596236) false).map Grid.toRows)
private def box36647_4_gram137_left : Option (Grid 11) := box36647_4_gram137_leftRows.map Grid.ofRows
private theorem box36647_4_gram137_left_eq : splitChild? row36647Orientation.signs box36647_4_gram121_right 0 0 4 6 (-170735203596236) false = box36647_4_gram137_left := by decide +kernel

private def box36647_4_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram121_right 0 0 4 6 (-170735203596236) true).map Grid.toRows)
private def box36647_4_gram137_right : Option (Grid 11) := box36647_4_gram137_rightRows.map Grid.ofRows
private theorem box36647_4_gram137_right_eq : splitChild? row36647Orientation.signs box36647_4_gram121_right 0 0 4 6 (-170735203596236) true = box36647_4_gram137_right := by decide +kernel

private def box36647_4_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram137_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864))).map Grid.toRows)
private def box36647_4_gram138_run0 : Option (Grid 11) := box36647_4_gram138_run0Rows.map Grid.ofRows
private theorem box36647_4_gram138_run0_eq : (box36647_4_gram137_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864)) = box36647_4_gram138_run0 := by decide +kernel

private theorem box36647_4_gram138_run : box36647_4_gram137_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864) = box36647_4_gram138_run0 :=
  box36647_4_gram138_run0_eq

private def box36647_4_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram138_run0 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram138_left : Option (Grid 11) := box36647_4_gram138_leftRows.map Grid.ofRows
private theorem box36647_4_gram138_left_eq : splitChild? row36647Orientation.signs box36647_4_gram138_run0 0 0 4 5 (29759997443728) false = box36647_4_gram138_left := by decide +kernel

private def box36647_4_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram138_run0 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram138_right : Option (Grid 11) := box36647_4_gram138_rightRows.map Grid.ofRows
private theorem box36647_4_gram138_right_eq : splitChild? row36647Orientation.signs box36647_4_gram138_run0 0 0 4 5 (29759997443728) true = box36647_4_gram138_right := by decide +kernel

private def box36647_4_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram138_left.bind (run row36647Orientation.signs 3 0x915495644051))).map Grid.toRows)
private def box36647_4_gram139_run0 : Option (Grid 11) := box36647_4_gram139_run0Rows.map Grid.ofRows
private theorem box36647_4_gram139_run0_eq : (box36647_4_gram138_left.bind (run row36647Orientation.signs 3 0x915495644051)) = box36647_4_gram139_run0 := by decide +kernel

private theorem box36647_4_gram139_run : box36647_4_gram138_left.bind (run row36647Orientation.signs 3 0x915495644051) = box36647_4_gram139_run0 :=
  box36647_4_gram139_run0_eq

private def box36647_4_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram139_run0 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram139_left : Option (Grid 11) := box36647_4_gram139_leftRows.map Grid.ofRows
private theorem box36647_4_gram139_left_eq : splitChild? row36647Orientation.signs box36647_4_gram139_run0 0 0 4 6 (-183551131428282) false = box36647_4_gram139_left := by decide +kernel

private def box36647_4_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram139_run0 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram139_right : Option (Grid 11) := box36647_4_gram139_rightRows.map Grid.ofRows
private theorem box36647_4_gram139_right_eq : splitChild? row36647Orientation.signs box36647_4_gram139_run0 0 0 4 6 (-183551131428282) true = box36647_4_gram139_right := by decide +kernel

private def box36647_4_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram139_left.bind (run row36647Orientation.signs 8 0x4296925442969254429642516194915492a6a4968694a9649564))).map Grid.toRows)
private def box36647_4_gram140_run0 : Option (Grid 11) := box36647_4_gram140_run0Rows.map Grid.ofRows
private theorem box36647_4_gram140_run0_eq : (box36647_4_gram139_left.bind (run row36647Orientation.signs 8 0x4296925442969254429642516194915492a6a4968694a9649564)) = box36647_4_gram140_run0 := by decide +kernel

private def box36647_4_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram140_run0.bind (run row36647Orientation.signs 5 0x42969254429692544296))).map Grid.toRows)
private def box36647_4_gram140_run8 : Option (Grid 11) := box36647_4_gram140_run8Rows.map Grid.ofRows
private theorem box36647_4_gram140_run8_eq : (box36647_4_gram140_run0.bind (run row36647Orientation.signs 5 0x42969254429692544296)) = box36647_4_gram140_run8 := by decide +kernel

private theorem box36647_4_gram140_run : box36647_4_gram139_left.bind (run row36647Orientation.signs 13 0x4296925442969254429642516194915492a6a4968694a9649564) = box36647_4_gram140_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x4296925442969254429642516194915492a6a4968694a9649564 box36647_4_gram140_run0_eq (box36647_4_gram140_run8_eq)

private def box36647_4_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram140_run8 0 0 5 6 (157919275764189) false).map Grid.toRows)
private def box36647_4_gram140_left : Option (Grid 11) := box36647_4_gram140_leftRows.map Grid.ofRows
private theorem box36647_4_gram140_left_eq : splitChild? row36647Orientation.signs box36647_4_gram140_run8 0 0 5 6 (157919275764189) false = box36647_4_gram140_left := by decide +kernel

private def box36647_4_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram140_run8 0 0 5 6 (157919275764189) true).map Grid.toRows)
private def box36647_4_gram140_right : Option (Grid 11) := box36647_4_gram140_rightRows.map Grid.ofRows
private theorem box36647_4_gram140_right_eq : splitChild? row36647Orientation.signs box36647_4_gram140_run8 0 0 5 6 (157919275764189) true = box36647_4_gram140_right := by decide +kernel

private def box36647_4_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram140_left.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a461949154a062615221a6a465a26542659564))).map Grid.toRows)
private def box36647_4_gram141_run0 : Option (Grid 11) := box36647_4_gram141_run0Rows.map Grid.ofRows
private theorem box36647_4_gram141_run0_eq : (box36647_4_gram140_left.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a461949154a062615221a6a465a26542659564)) = box36647_4_gram141_run0 := by decide +kernel

private def box36647_4_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram141_run0.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a46194))).map Grid.toRows)
private def box36647_4_gram141_run8 : Option (Grid 11) := box36647_4_gram141_run8Rows.map Grid.ofRows
private theorem box36647_4_gram141_run8_eq : (box36647_4_gram141_run0.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a46194)) = box36647_4_gram141_run8 := by decide +kernel

private def box36647_4_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram141_run8.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a165806598548654615421545062))).map Grid.toRows)
private def box36647_4_gram141_run16 : Option (Grid 11) := box36647_4_gram141_run16Rows.map Grid.ofRows
private theorem box36647_4_gram141_run16_eq : (box36647_4_gram141_run8.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a165806598548654615421545062)) = box36647_4_gram141_run16 := by decide +kernel

private def box36647_4_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram141_run16.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a6))).map Grid.toRows)
private def box36647_4_gram141_run24 : Option (Grid 11) := box36647_4_gram141_run24Rows.map Grid.ofRows
private theorem box36647_4_gram141_run24_eq : (box36647_4_gram141_run16.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a6)) = box36647_4_gram141_run24 := by decide +kernel

private def box36647_4_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram141_run24.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a961))).map Grid.toRows)
private def box36647_4_gram141_run32 : Option (Grid 11) := box36647_4_gram141_run32Rows.map Grid.ofRows
private theorem box36647_4_gram141_run32_eq : (box36647_4_gram141_run24.bind (run row36647Orientation.signs 8 0x814040a8a4988065a084508498548654805460524081a961)) = box36647_4_gram141_run32 := by decide +kernel

private def box36647_4_gram141_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram141_run32.bind (run row36647Orientation.signs 4 0x814040a8a4988065))).map Grid.toRows)
private def box36647_4_gram141_run40 : Option (Grid 11) := box36647_4_gram141_run40Rows.map Grid.ofRows
private theorem box36647_4_gram141_run40_eq : (box36647_4_gram141_run32.bind (run row36647Orientation.signs 4 0x814040a8a4988065)) = box36647_4_gram141_run40 := by decide +kernel

private theorem box36647_4_gram141_run : box36647_4_gram140_left.bind (run row36647Orientation.signs 44 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a461949154a062615221a6a465a26542659564) = box36647_4_gram141_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a461949154a062615221a6a465a26542659564 box36647_4_gram141_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a46194 box36647_4_gram141_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a165806598548654615421545062 box36647_4_gram141_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a6 box36647_4_gram141_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x814040a8a4988065a084508498548654805460524081a961 box36647_4_gram141_run32_eq (box36647_4_gram141_run40_eq)))))

def box36647_4_gram141 : Tree 11 := .close 44 0x814040a8a4988065a084508498548654805460524081a96150614051a02150218120821082a985a681a6a16580659854865461542154506261526052a961506185a6216586a461949154a062615221a6a465a26542659564
private theorem box36647_4_gram141_checked : box36647_4_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram140_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram141_run (by decide +kernel)

private def box36647_4_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram140_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a752425185a621a64296a465a265956492546154))).map Grid.toRows)
private def box36647_4_gram142_run0 : Option (Grid 11) := box36647_4_gram142_run0Rows.map Grid.ofRows
private theorem box36647_4_gram142_run0_eq : (box36647_4_gram140_right.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a752425185a621a64296a465a265956492546154)) = box36647_4_gram142_run0 := by decide +kernel

private def box36647_4_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram142_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a7524251))).map Grid.toRows)
private def box36647_4_gram142_run8 : Option (Grid 11) := box36647_4_gram142_run8Rows.map Grid.ofRows
private theorem box36647_4_gram142_run8_eq : (box36647_4_gram142_run0.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a7524251)) = box36647_4_gram142_run8 := by decide +kernel

private def box36647_4_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram142_run8.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296))).map Grid.toRows)
private def box36647_4_gram142_run16 : Option (Grid 11) := box36647_4_gram142_run16Rows.map Grid.ofRows
private theorem box36647_4_gram142_run16_eq : (box36647_4_gram142_run8.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296)) = box36647_4_gram142_run16 := by decide +kernel

private def box36647_4_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram142_run16.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041))).map Grid.toRows)
private def box36647_4_gram142_run24 : Option (Grid 11) := box36647_4_gram142_run24Rows.map Grid.ofRows
private theorem box36647_4_gram142_run24_eq : (box36647_4_gram142_run16.bind (run row36647Orientation.signs 8 0x50845042408185418120821082a99854805440518041)) = box36647_4_gram142_run24 := by decide +kernel

private def box36647_4_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram142_run24.bind (run row36647Orientation.signs 3 0x508450424081))).map Grid.toRows)
private def box36647_4_gram142_run32 : Option (Grid 11) := box36647_4_gram142_run32Rows.map Grid.ofRows
private theorem box36647_4_gram142_run32_eq : (box36647_4_gram142_run24.bind (run row36647Orientation.signs 3 0x508450424081)) = box36647_4_gram142_run32 := by decide +kernel

private theorem box36647_4_gram142_run : box36647_4_gram140_right.bind (run row36647Orientation.signs 35 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a752425185a621a64296a465a265956492546154) = box36647_4_gram142_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a752425185a621a64296a465a265956492546154 box36647_4_gram142_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a7524251 box36647_4_gram142_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296 box36647_4_gram142_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x50845042408185418120821082a99854805440518041 box36647_4_gram142_run24_eq (box36647_4_gram142_run32_eq))))

def box36647_4_gram142 : Tree 11 := .close 35 0x50845042408185418120821082a99854805440518041502185a92154a961425181a921a94296927676a5a964985492549154a752425185a621a64296a465a265956492546154
private theorem box36647_4_gram142_checked : box36647_4_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram140_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram142_run (by decide +kernel)

def box36647_4_gram140 : Tree 11 := .split 13 0x4296925442969254429642516194915492a6a4968694a9649564 5 6 (157919275764189) box36647_4_gram141 box36647_4_gram142
private theorem box36647_4_gram140_checked : box36647_4_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram139_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram140_run box36647_4_gram140_left_eq box36647_4_gram140_right_eq box36647_4_gram141_checked box36647_4_gram142_checked

private def box36647_4_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram139_right.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6426561949154615242a621a661949564))).map Grid.toRows)
private def box36647_4_gram143_run0 : Option (Grid 11) := box36647_4_gram143_run0Rows.map Grid.ofRows
private theorem box36647_4_gram143_run0_eq : (box36647_4_gram139_right.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6426561949154615242a621a661949564)) = box36647_4_gram143_run0 := by decide +kernel

private def box36647_4_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram143_run0.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6))).map Grid.toRows)
private def box36647_4_gram143_run8 : Option (Grid 11) := box36647_4_gram143_run8Rows.map Grid.ofRows
private theorem box36647_4_gram143_run8_eq : (box36647_4_gram143_run0.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6)) = box36647_4_gram143_run8 := by decide +kernel

private def box36647_4_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram143_run8.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a9616152))).map Grid.toRows)
private def box36647_4_gram143_run16 : Option (Grid 11) := box36647_4_gram143_run16Rows.map Grid.ofRows
private theorem box36647_4_gram143_run16_eq : (box36647_4_gram143_run8.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a9616152)) = box36647_4_gram143_run16 := by decide +kernel

private def box36647_4_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram143_run16.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a9))).map Grid.toRows)
private def box36647_4_gram143_run24 : Option (Grid 11) := box36647_4_gram143_run24Rows.map Grid.ofRows
private theorem box36647_4_gram143_run24_eq : (box36647_4_gram143_run16.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a9)) = box36647_4_gram143_run24 := by decide +kernel

private def box36647_4_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram143_run24.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541))).map Grid.toRows)
private def box36647_4_gram143_run32 : Option (Grid 11) := box36647_4_gram143_run32Rows.map Grid.ofRows
private theorem box36647_4_gram143_run32_eq : (box36647_4_gram143_run24.bind (run row36647Orientation.signs 8 0x408686a54085406550846054865260528542504240818541)) = box36647_4_gram143_run32 := by decide +kernel

private def box36647_4_gram143_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram143_run32.bind (run row36647Orientation.signs 4 0x408686a540854065))).map Grid.toRows)
private def box36647_4_gram143_run40 : Option (Grid 11) := box36647_4_gram143_run40Rows.map Grid.ofRows
private theorem box36647_4_gram143_run40_eq : (box36647_4_gram143_run32.bind (run row36647Orientation.signs 4 0x408686a540854065)) = box36647_4_gram143_run40 := by decide +kernel

private theorem box36647_4_gram143_run : box36647_4_gram139_right.bind (run row36647Orientation.signs 44 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6426561949154615242a621a661949564) = box36647_4_gram143_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6426561949154615242a621a661949564 box36647_4_gram143_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6 box36647_4_gram143_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a9616152 box36647_4_gram143_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a9 box36647_4_gram143_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x408686a54085406550846054865260528542504240818541 box36647_4_gram143_run32_eq (box36647_4_gram143_run40_eq)))))

def box36647_4_gram143 : Tree 11 := .close 44 0x408686a54085406550846054865260528542504240818541812082105084408180418120821082a998548054804185a981a99854a961615240515021215421656152425185a621a6426561949154615242a621a661949564
private theorem box36647_4_gram143_checked : box36647_4_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram143_run (by decide +kernel)

def box36647_4_gram139 : Tree 11 := .split 3 0x915495644051 4 6 (-183551131428282) box36647_4_gram140 box36647_4_gram143
private theorem box36647_4_gram139_checked : box36647_4_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram138_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram139_run box36647_4_gram139_left_eq box36647_4_gram139_right_eq box36647_4_gram140_checked box36647_4_gram143_checked

private def box36647_4_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram138_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692a1915495644251))).map Grid.toRows)
private def box36647_4_gram144_run0 : Option (Grid 11) := box36647_4_gram144_run0Rows.map Grid.ofRows
private theorem box36647_4_gram144_run0_eq : (box36647_4_gram138_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692a1915495644251)) = box36647_4_gram144_run0 := by decide +kernel

private def box36647_4_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram144_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_4_gram144_run8 : Option (Grid 11) := box36647_4_gram144_run8Rows.map Grid.ofRows
private theorem box36647_4_gram144_run8_eq : (box36647_4_gram144_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_4_gram144_run8 := by decide +kernel

private theorem box36647_4_gram144_run : box36647_4_gram138_right.bind (run row36647Orientation.signs 9 0x4296925442969254429692a1915495644251) = box36647_4_gram144_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4296925442969254429692a1915495644251 box36647_4_gram144_run0_eq (box36647_4_gram144_run8_eq)

private def box36647_4_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram144_run8 0 0 4 6 (-183551131428282) false).map Grid.toRows)
private def box36647_4_gram144_left : Option (Grid 11) := box36647_4_gram144_leftRows.map Grid.ofRows
private theorem box36647_4_gram144_left_eq : splitChild? row36647Orientation.signs box36647_4_gram144_run8 0 0 4 6 (-183551131428282) false = box36647_4_gram144_left := by decide +kernel

private def box36647_4_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram144_run8 0 0 4 6 (-183551131428282) true).map Grid.toRows)
private def box36647_4_gram144_right : Option (Grid 11) := box36647_4_gram144_rightRows.map Grid.ofRows
private theorem box36647_4_gram144_right_eq : splitChild? row36647Orientation.signs box36647_4_gram144_run8 0 0 4 6 (-183551131428282) true = box36647_4_gram144_right := by decide +kernel

private def box36647_4_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram144_left.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a96498549254915485a6a4964296956492546154))).map Grid.toRows)
private def box36647_4_gram145_run0 : Option (Grid 11) := box36647_4_gram145_run0Rows.map Grid.ofRows
private theorem box36647_4_gram145_run0_eq : (box36647_4_gram144_left.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a96498549254915485a6a4964296956492546154)) = box36647_4_gram145_run0 := by decide +kernel

private def box36647_4_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run0.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a9649854))).map Grid.toRows)
private def box36647_4_gram145_run8 : Option (Grid 11) := box36647_4_gram145_run8Rows.map Grid.ofRows
private theorem box36647_4_gram145_run8_eq : (box36647_4_gram145_run0.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a9649854)) = box36647_4_gram145_run8 := by decide +kernel

private def box36647_4_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run8.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a9429692542154))).map Grid.toRows)
private def box36647_4_gram145_run16 : Option (Grid 11) := box36647_4_gram145_run16Rows.map Grid.ofRows
private theorem box36647_4_gram145_run16_eq : (box36647_4_gram145_run8.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a9429692542154)) = box36647_4_gram145_run16 := by decide +kernel

private def box36647_4_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run16.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a9429698549254815421546152))).map Grid.toRows)
private def box36647_4_gram145_run24 : Option (Grid 11) := box36647_4_gram145_run24Rows.map Grid.ofRows
private theorem box36647_4_gram145_run24_eq : (box36647_4_gram145_run16.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a9429698549254815421546152)) = box36647_4_gram145_run24 := by decide +kernel

private def box36647_4_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run24.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041))).map Grid.toRows)
private def box36647_4_gram145_run32 : Option (Grid 11) := box36647_4_gram145_run32Rows.map Grid.ofRows
private theorem box36647_4_gram145_run32_eq : (box36647_4_gram145_run24.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041)) = box36647_4_gram145_run32 := by decide +kernel

private def box36647_4_gram145_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run32.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a94296))).map Grid.toRows)
private def box36647_4_gram145_run40 : Option (Grid 11) := box36647_4_gram145_run40Rows.map Grid.ofRows
private theorem box36647_4_gram145_run40_eq : (box36647_4_gram145_run32.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a94296)) = box36647_4_gram145_run40 := by decide +kernel

private def box36647_4_gram145_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run40.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081))).map Grid.toRows)
private def box36647_4_gram145_run48 : Option (Grid 11) := box36647_4_gram145_run48Rows.map Grid.ofRows
private theorem box36647_4_gram145_run48_eq : (box36647_4_gram145_run40.bind (run row36647Orientation.signs 8 0x4280825082408520821085a982a9408550849854805450424081)) = box36647_4_gram145_run48 := by decide +kernel

private def box36647_4_gram145_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram145_run48.bind (run row36647Orientation.signs 5 0x42808250824085208210))).map Grid.toRows)
private def box36647_4_gram145_run56 : Option (Grid 11) := box36647_4_gram145_run56Rows.map Grid.ofRows
private theorem box36647_4_gram145_run56_eq : (box36647_4_gram145_run48.bind (run row36647Orientation.signs 5 0x42808250824085208210)) = box36647_4_gram145_run56 := by decide +kernel

private theorem box36647_4_gram145_run : box36647_4_gram144_left.bind (run row36647Orientation.signs 61 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a96498549254915485a6a4964296956492546154) = box36647_4_gram145_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a96498549254915485a6a4964296956492546154 box36647_4_gram145_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a9649854 box36647_4_gram145_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a9429692542154 box36647_4_gram145_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a9429698549254815421546152 box36647_4_gram145_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041 box36647_4_gram145_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a94296 box36647_4_gram145_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x4280825082408520821085a982a9408550849854805450424081 box36647_4_gram145_run48_eq (box36647_4_gram145_run56_eq)))))))

def box36647_4_gram145 : Tree 11 := .close 61 0x4280825082408520821085a982a9408550849854805450424081a961405150218120821085a982a9429698549254215480546152a96140518041502185a94296985492548154215461529542a961405185a981a94296925421546152a961425121a942966194a96498549254915485a6a4964296956492546154
private theorem box36647_4_gram145_checked : box36647_4_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram144_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram145_run (by decide +kernel)

private def box36647_4_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram144_right.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a96142966194926492546152425121a94296a96492549154a465426598649564))).map Grid.toRows)
private def box36647_4_gram146_run0 : Option (Grid 11) := box36647_4_gram146_run0Rows.map Grid.ofRows
private theorem box36647_4_gram146_run0_eq : (box36647_4_gram144_right.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a96142966194926492546152425121a94296a96492549154a465426598649564)) = box36647_4_gram146_run0 := by decide +kernel

private def box36647_4_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram146_run0.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a96142966194926492546152425121a9))).map Grid.toRows)
private def box36647_4_gram146_run8 : Option (Grid 11) := box36647_4_gram146_run8Rows.map Grid.ofRows
private theorem box36647_4_gram146_run8_eq : (box36647_4_gram146_run0.bind (run row36647Orientation.signs 8 0x508480544051502185a921549562a96142966194926492546152425121a9)) = box36647_4_gram146_run8 := by decide +kernel

private def box36647_4_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram146_run8.bind (run row36647Orientation.signs 7 0x508480544051502185a921549562))).map Grid.toRows)
private def box36647_4_gram146_run16 : Option (Grid 11) := box36647_4_gram146_run16Rows.map Grid.ofRows
private theorem box36647_4_gram146_run16_eq : (box36647_4_gram146_run8.bind (run row36647Orientation.signs 7 0x508480544051502185a921549562)) = box36647_4_gram146_run16 := by decide +kernel

private theorem box36647_4_gram146_run : box36647_4_gram144_right.bind (run row36647Orientation.signs 23 0x508480544051502185a921549562a96142966194926492546152425121a94296a96492549154a465426598649564) = box36647_4_gram146_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x508480544051502185a921549562a96142966194926492546152425121a94296a96492549154a465426598649564 box36647_4_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x508480544051502185a921549562a96142966194926492546152425121a9 box36647_4_gram146_run8_eq (box36647_4_gram146_run16_eq))

def box36647_4_gram146 : Tree 11 := .close 23 0x508480544051502185a921549562a96142966194926492546152425121a94296a96492549154a465426598649564
private theorem box36647_4_gram146_checked : box36647_4_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram144_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram146_run (by decide +kernel)

def box36647_4_gram144 : Tree 11 := .split 9 0x4296925442969254429692a1915495644251 4 6 (-183551131428282) box36647_4_gram145 box36647_4_gram146
private theorem box36647_4_gram144_checked : box36647_4_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram138_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram144_run box36647_4_gram144_left_eq box36647_4_gram144_right_eq box36647_4_gram145_checked box36647_4_gram146_checked

def box36647_4_gram138 : Tree 11 := .split 5 0xa96482a6a49686949864 4 5 (29759997443728) box36647_4_gram139 box36647_4_gram144
private theorem box36647_4_gram138_checked : box36647_4_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram137_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram138_run box36647_4_gram138_left_eq box36647_4_gram138_right_eq box36647_4_gram139_checked box36647_4_gram144_checked

private def box36647_4_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram137_right.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_4_gram147_run0 : Option (Grid 11) := box36647_4_gram147_run0Rows.map Grid.ofRows
private theorem box36647_4_gram147_run0_eq : (box36647_4_gram137_right.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_4_gram147_run0 := by decide +kernel

private theorem box36647_4_gram147_run : box36647_4_gram137_right.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_4_gram147_run0 :=
  box36647_4_gram147_run0_eq

private def box36647_4_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram147_run0 0 0 4 5 (29759997443728) false).map Grid.toRows)
private def box36647_4_gram147_left : Option (Grid 11) := box36647_4_gram147_leftRows.map Grid.ofRows
private theorem box36647_4_gram147_left_eq : splitChild? row36647Orientation.signs box36647_4_gram147_run0 0 0 4 5 (29759997443728) false = box36647_4_gram147_left := by decide +kernel

private def box36647_4_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram147_run0 0 0 4 5 (29759997443728) true).map Grid.toRows)
private def box36647_4_gram147_right : Option (Grid 11) := box36647_4_gram147_rightRows.map Grid.ofRows
private theorem box36647_4_gram147_right_eq : splitChild? row36647Orientation.signs box36647_4_gram147_run0 0 0 4 5 (29759997443728) true = box36647_4_gram147_right := by decide +kernel

private def box36647_4_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram147_left.bind (run row36647Orientation.signs 8 0x6542425121a6a2654265619491546542425142a621a6a465619495649154))).map Grid.toRows)
private def box36647_4_gram148_run0 : Option (Grid 11) := box36647_4_gram148_run0Rows.map Grid.ofRows
private theorem box36647_4_gram148_run0_eq : (box36647_4_gram147_left.bind (run row36647Orientation.signs 8 0x6542425121a6a2654265619491546542425142a621a6a465619495649154)) = box36647_4_gram148_run0 := by decide +kernel

private def box36647_4_gram148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram148_run0.bind (run row36647Orientation.signs 7 0x6542425121a6a265426561949154))).map Grid.toRows)
private def box36647_4_gram148_run8 : Option (Grid 11) := box36647_4_gram148_run8Rows.map Grid.ofRows
private theorem box36647_4_gram148_run8_eq : (box36647_4_gram148_run0.bind (run row36647Orientation.signs 7 0x6542425121a6a265426561949154)) = box36647_4_gram148_run8 := by decide +kernel

private theorem box36647_4_gram148_run : box36647_4_gram147_left.bind (run row36647Orientation.signs 15 0x6542425121a6a2654265619491546542425142a621a6a465619495649154) = box36647_4_gram148_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6542425121a6a2654265619491546542425142a621a6a465619495649154 box36647_4_gram148_run0_eq (box36647_4_gram148_run8_eq)

def box36647_4_gram148 : Tree 11 := .close 15 0x6542425121a6a2654265619491546542425142a621a6a465619495649154
private theorem box36647_4_gram148_checked : box36647_4_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram147_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram148_run (by decide +kernel)

private def box36647_4_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram147_right.bind (run row36647Orientation.signs 8 0x6542425142652165654242514296615292a1a96121a661949154615221a6619495649154))).map Grid.toRows)
private def box36647_4_gram149_run0 : Option (Grid 11) := box36647_4_gram149_run0Rows.map Grid.ofRows
private theorem box36647_4_gram149_run0_eq : (box36647_4_gram147_right.bind (run row36647Orientation.signs 8 0x6542425142652165654242514296615292a1a96121a661949154615221a6619495649154)) = box36647_4_gram149_run0 := by decide +kernel

private def box36647_4_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram149_run0.bind (run row36647Orientation.signs 8 0x6542425142652165654242514296615292a1a961))).map Grid.toRows)
private def box36647_4_gram149_run8 : Option (Grid 11) := box36647_4_gram149_run8Rows.map Grid.ofRows
private theorem box36647_4_gram149_run8_eq : (box36647_4_gram149_run0.bind (run row36647Orientation.signs 8 0x6542425142652165654242514296615292a1a961)) = box36647_4_gram149_run8 := by decide +kernel

private def box36647_4_gram149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram149_run8.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_4_gram149_run16 : Option (Grid 11) := box36647_4_gram149_run16Rows.map Grid.ofRows
private theorem box36647_4_gram149_run16_eq : (box36647_4_gram149_run8.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_4_gram149_run16 := by decide +kernel

private theorem box36647_4_gram149_run : box36647_4_gram147_right.bind (run row36647Orientation.signs 18 0x6542425142652165654242514296615292a1a96121a661949154615221a6619495649154) = box36647_4_gram149_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x6542425142652165654242514296615292a1a96121a661949154615221a6619495649154 box36647_4_gram149_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x6542425142652165654242514296615292a1a961 box36647_4_gram149_run8_eq (box36647_4_gram149_run16_eq))

def box36647_4_gram149 : Tree 11 := .close 18 0x6542425142652165654242514296615292a1a96121a661949154615221a6619495649154
private theorem box36647_4_gram149_checked : box36647_4_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram147_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram149_run (by decide +kernel)

def box36647_4_gram147 : Tree 11 := .split 2 0xa9649564 4 5 (29759997443728) box36647_4_gram148 box36647_4_gram149
private theorem box36647_4_gram147_checked : box36647_4_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram137_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram147_run box36647_4_gram147_left_eq box36647_4_gram147_right_eq box36647_4_gram148_checked box36647_4_gram149_checked

def box36647_4_gram137 : Tree 11 := .split 0 0x0 4 6 (-170735203596236) box36647_4_gram138 box36647_4_gram147
private theorem box36647_4_gram137_checked : box36647_4_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram121_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram137_run box36647_4_gram137_left_eq box36647_4_gram137_right_eq box36647_4_gram138_checked box36647_4_gram147_checked

def box36647_4_gram121 : Tree 11 := .split 3 0x615221a5a265 4 5 (16944069611682) box36647_4_gram122 box36647_4_gram137
theorem box36647_4_gram121_checked : box36647_4_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram120_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram121_run box36647_4_gram121_left_eq box36647_4_gram121_right_eq box36647_4_gram122_checked box36647_4_gram137_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
