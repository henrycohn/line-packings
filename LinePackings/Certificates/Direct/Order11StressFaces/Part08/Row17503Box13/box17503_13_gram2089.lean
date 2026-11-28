module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram2089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2088_left.bind (run row17503Orientation.signs 8 0x51a454a191a451a454a1a941519891a451a4a94191a887a1))).map Grid.toRows)
private def box17503_13_gram2089_run0 : Option (Grid 11) := box17503_13_gram2089_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2089_run0_eq : (box17503_13_gram2088_left.bind (run row17503Orientation.signs 8 0x51a454a191a451a454a1a941519891a451a4a94191a887a1)) = box17503_13_gram2089_run0 := by decide +kernel

private def box17503_13_gram2089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2089_run0.bind (run row17503Orientation.signs 4 0x51a454a191a451a4))).map Grid.toRows)
private def box17503_13_gram2089_run8 : Option (Grid 11) := box17503_13_gram2089_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2089_run8_eq : (box17503_13_gram2089_run0.bind (run row17503Orientation.signs 4 0x51a454a191a451a4)) = box17503_13_gram2089_run8 := by decide +kernel

private theorem box17503_13_gram2089_run : box17503_13_gram2088_left.bind (run row17503Orientation.signs 12 0x51a454a191a451a454a1a941519891a451a4a94191a887a1) = box17503_13_gram2089_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x51a454a191a451a454a1a941519891a451a4a94191a887a1 box17503_13_gram2089_run0_eq (box17503_13_gram2089_run8_eq)

private def box17503_13_gram2089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2089_run8 0 0 1 8 (176191523173517) false).map Grid.toRows)
private def box17503_13_gram2089_left : Option (Grid 11) := box17503_13_gram2089_leftRows.map Grid.ofRows
private theorem box17503_13_gram2089_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2089_run8 0 0 1 8 (176191523173517) false = box17503_13_gram2089_left := by decide +kernel

private def box17503_13_gram2089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2089_run8 0 0 1 8 (176191523173517) true).map Grid.toRows)
private def box17503_13_gram2089_right : Option (Grid 11) := box17503_13_gram2089_rightRows.map Grid.ofRows
private theorem box17503_13_gram2089_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2089_run8 0 0 1 8 (176191523173517) true = box17503_13_gram2089_right := by decide +kernel

private def box17503_13_gram2090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2089_left.bind (run row17503Orientation.signs 7 0x503153a8a37171839381a0818031))).map Grid.toRows)
private def box17503_13_gram2090_run0 : Option (Grid 11) := box17503_13_gram2090_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2090_run0_eq : (box17503_13_gram2089_left.bind (run row17503Orientation.signs 7 0x503153a8a37171839381a0818031)) = box17503_13_gram2090_run0 := by decide +kernel

private theorem box17503_13_gram2090_run : box17503_13_gram2089_left.bind (run row17503Orientation.signs 7 0x503153a8a37171839381a0818031) = box17503_13_gram2090_run0 :=
  box17503_13_gram2090_run0_eq

private def box17503_13_gram2090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2090_run0 0 0 1 10 (163102426405524) false).map Grid.toRows)
private def box17503_13_gram2090_left : Option (Grid 11) := box17503_13_gram2090_leftRows.map Grid.ofRows
private theorem box17503_13_gram2090_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2090_run0 0 0 1 10 (163102426405524) false = box17503_13_gram2090_left := by decide +kernel

private def box17503_13_gram2090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2090_run0 0 0 1 10 (163102426405524) true).map Grid.toRows)
private def box17503_13_gram2090_right : Option (Grid 11) := box17503_13_gram2090_rightRows.map Grid.ofRows
private theorem box17503_13_gram2090_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2090_run0 0 0 1 10 (163102426405524) true = box17503_13_gram2090_right := by decide +kernel

private def box17503_13_gram2091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2090_left.bind (run row17503Orientation.signs 3 0x95a340a1a031))).map Grid.toRows)
private def box17503_13_gram2091_run0 : Option (Grid 11) := box17503_13_gram2091_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2091_run0_eq : (box17503_13_gram2090_left.bind (run row17503Orientation.signs 3 0x95a340a1a031)) = box17503_13_gram2091_run0 := by decide +kernel

private theorem box17503_13_gram2091_run : box17503_13_gram2090_left.bind (run row17503Orientation.signs 3 0x95a340a1a031) = box17503_13_gram2091_run0 :=
  box17503_13_gram2091_run0_eq

private def box17503_13_gram2091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2091_run0 0 0 8 10 (-88835589508002) false).map Grid.toRows)
private def box17503_13_gram2091_left : Option (Grid 11) := box17503_13_gram2091_leftRows.map Grid.ofRows
private theorem box17503_13_gram2091_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2091_run0 0 0 8 10 (-88835589508002) false = box17503_13_gram2091_left := by decide +kernel

private def box17503_13_gram2091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2091_run0 0 0 8 10 (-88835589508002) true).map Grid.toRows)
private def box17503_13_gram2091_right : Option (Grid 11) := box17503_13_gram2091_rightRows.map Grid.ofRows
private theorem box17503_13_gram2091_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2091_run0 0 0 8 10 (-88835589508002) true = box17503_13_gram2091_right := by decide +kernel

private def box17503_13_gram2092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2091_left.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a886a791a4718387a184a1a981a381a081))).map Grid.toRows)
private def box17503_13_gram2092_run0 : Option (Grid 11) := box17503_13_gram2092_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run0_eq : (box17503_13_gram2091_left.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a886a791a4718387a184a1a981a381a081)) = box17503_13_gram2092_run0 := by decide +kernel

private def box17503_13_gram2092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run0.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a8))).map Grid.toRows)
private def box17503_13_gram2092_run8 : Option (Grid 11) := box17503_13_gram2092_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run8_eq : (box17503_13_gram2092_run0.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a8)) = box17503_13_gram2092_run8 := by decide +kernel

private def box17503_13_gram2092_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run8.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a8))).map Grid.toRows)
private def box17503_13_gram2092_run16 : Option (Grid 11) := box17503_13_gram2092_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run16_eq : (box17503_13_gram2092_run8.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a8)) = box17503_13_gram2092_run16 := by decide +kernel

private def box17503_13_gram2092_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run16.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a164806598))).map Grid.toRows)
private def box17503_13_gram2092_run24 : Option (Grid 11) := box17503_13_gram2092_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run24_eq : (box17503_13_gram2092_run16.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a164806598)) = box17503_13_gram2092_run24 := by decide +kernel

private def box17503_13_gram2092_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run24.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251))).map Grid.toRows)
private def box17503_13_gram2092_run32 : Option (Grid 11) := box17503_13_gram2092_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run32_eq : (box17503_13_gram2092_run24.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251)) = box17503_13_gram2092_run32 := by decide +kernel

private def box17503_13_gram2092_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run32.bind (run row17503Orientation.signs 8 0x65986194608460528671648065986194608460528671648065986194608460528671648065986194))).map Grid.toRows)
private def box17503_13_gram2092_run40 : Option (Grid 11) := box17503_13_gram2092_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run40_eq : (box17503_13_gram2092_run32.bind (run row17503Orientation.signs 8 0x65986194608460528671648065986194608460528671648065986194608460528671648065986194)) = box17503_13_gram2092_run40 := by decide +kernel

private def box17503_13_gram2092_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run40.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480))).map Grid.toRows)
private def box17503_13_gram2092_run48 : Option (Grid 11) := box17503_13_gram2092_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run48_eq : (box17503_13_gram2092_run40.bind (run row17503Orientation.signs 8 0x659861946084605286716480659861946084605286716480)) = box17503_13_gram2092_run48 := by decide +kernel

private def box17503_13_gram2092_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_run48.bind (run row17503Orientation.signs 4 0x6598619460846052))).map Grid.toRows)
private def box17503_13_gram2092_run56 : Option (Grid 11) := box17503_13_gram2092_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2092_run56_eq : (box17503_13_gram2092_run48.bind (run row17503Orientation.signs 4 0x6598619460846052)) = box17503_13_gram2092_run56 := by decide +kernel

private theorem box17503_13_gram2092_run : box17503_13_gram2091_left.bind (run row17503Orientation.signs 60 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a886a791a4718387a184a1a981a381a081) = box17503_13_gram2092_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a886a791a4718387a184a1a981a381a081 box17503_13_gram2092_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a8 box17503_13_gram2092_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a8 box17503_13_gram2092_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a164806598 box17503_13_gram2092_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251 box17503_13_gram2092_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x65986194608460528671648065986194608460528671648065986194608460528671648065986194 box17503_13_gram2092_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x659861946084605286716480659861946084605286716480 box17503_13_gram2092_run48_eq (box17503_13_gram2092_run56_eq)))))))

private def box17503_13_gram2092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2092_run56 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2092_left : Option (Grid 11) := box17503_13_gram2092_leftRows.map Grid.ofRows
private theorem box17503_13_gram2092_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2092_run56 0 0 1 8 (164169362333132) false = box17503_13_gram2092_left := by decide +kernel

private def box17503_13_gram2092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2092_run56 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2092_right : Option (Grid 11) := box17503_13_gram2092_rightRows.map Grid.ofRows
private theorem box17503_13_gram2092_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2092_run56 0 0 1 8 (164169362333132) true = box17503_13_gram2092_right := by decide +kernel

private def box17503_13_gram2093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_left.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a18491a3819381a0819081867180316480))).map Grid.toRows)
private def box17503_13_gram2093_run0 : Option (Grid 11) := box17503_13_gram2093_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run0_eq : (box17503_13_gram2092_left.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a18491a3819381a0819081867180316480)) = box17503_13_gram2093_run0 := by decide +kernel

private def box17503_13_gram2093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2093_run0.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a1))).map Grid.toRows)
private def box17503_13_gram2093_run8 : Option (Grid 11) := box17503_13_gram2093_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run8_eq : (box17503_13_gram2093_run0.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a1)) = box17503_13_gram2093_run8 := by decide +kernel

private def box17503_13_gram2093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2093_run8.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a8))).map Grid.toRows)
private def box17503_13_gram2093_run16 : Option (Grid 11) := box17503_13_gram2093_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run16_eq : (box17503_13_gram2093_run8.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a8)) = box17503_13_gram2093_run16 := by decide +kernel

private def box17503_13_gram2093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2093_run16.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a390626052))).map Grid.toRows)
private def box17503_13_gram2093_run24 : Option (Grid 11) := box17503_13_gram2093_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run24_eq : (box17503_13_gram2093_run16.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a390626052)) = box17503_13_gram2093_run24 := by decide +kernel

private def box17503_13_gram2093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2093_run24.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a941918021802130612065985098))).map Grid.toRows)
private def box17503_13_gram2093_run32 : Option (Grid 11) := box17503_13_gram2093_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run32_eq : (box17503_13_gram2093_run24.bind (run row17503Orientation.signs 8 0x9130931091a49062605293819081927172617251a941918021802130612065985098)) = box17503_13_gram2093_run32 := by decide +kernel

private def box17503_13_gram2093_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2093_run32.bind (run row17503Orientation.signs 8 0x9130931091a4906260529381908192717261))).map Grid.toRows)
private def box17503_13_gram2093_run40 : Option (Grid 11) := box17503_13_gram2093_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run40_eq : (box17503_13_gram2093_run32.bind (run row17503Orientation.signs 8 0x9130931091a4906260529381908192717261)) = box17503_13_gram2093_run40 := by decide +kernel

private def box17503_13_gram2093_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2093_run40.bind (run row17503Orientation.signs 1 0x9130))).map Grid.toRows)
private def box17503_13_gram2093_run48 : Option (Grid 11) := box17503_13_gram2093_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2093_run48_eq : (box17503_13_gram2093_run40.bind (run row17503Orientation.signs 1 0x9130)) = box17503_13_gram2093_run48 := by decide +kernel

private theorem box17503_13_gram2093_run : box17503_13_gram2092_left.bind (run row17503Orientation.signs 49 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a18491a3819381a0819081867180316480) = box17503_13_gram2093_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a18491a3819381a0819081867180316480 box17503_13_gram2093_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a1 box17503_13_gram2093_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a8 box17503_13_gram2093_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a390626052 box17503_13_gram2093_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x9130931091a49062605293819081927172617251a941918021802130612065985098 box17503_13_gram2093_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x9130931091a4906260529381908192717261 box17503_13_gram2093_run40_eq (box17503_13_gram2093_run48_eq))))))

def box17503_13_gram2093 : Tree 11 := .close 49 0x9130931091a49062605293819081927172617251a94191802180213061206598509882a5829532956194608492a39062605275a192a197818671a2516480215053a850a865985198619460847183605284a18491a3819381a0819081867180316480
private theorem box17503_13_gram2093_checked : box17503_13_gram2093.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2092_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2093_run (by decide +kernel)

private def box17503_13_gram2094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2092_right.bind (run row17503Orientation.signs 8 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a170a1a981a681a38193814381a0818031))).map Grid.toRows)
private def box17503_13_gram2094_run0 : Option (Grid 11) := box17503_13_gram2094_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2094_run0_eq : (box17503_13_gram2092_right.bind (run row17503Orientation.signs 8 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a170a1a981a681a38193814381a0818031)) = box17503_13_gram2094_run0 := by decide +kernel

private def box17503_13_gram2094_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2094_run0.bind (run row17503Orientation.signs 8 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a1))).map Grid.toRows)
private def box17503_13_gram2094_run8 : Option (Grid 11) := box17503_13_gram2094_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2094_run8_eq : (box17503_13_gram2094_run0.bind (run row17503Orientation.signs 8 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a1)) = box17503_13_gram2094_run8 := by decide +kernel

private def box17503_13_gram2094_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2094_run8.bind (run row17503Orientation.signs 8 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7))).map Grid.toRows)
private def box17503_13_gram2094_run16 : Option (Grid 11) := box17503_13_gram2094_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2094_run16_eq : (box17503_13_gram2094_run8.bind (run row17503Orientation.signs 8 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7)) = box17503_13_gram2094_run16 := by decide +kernel

private def box17503_13_gram2094_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2094_run16.bind (run row17503Orientation.signs 8 0x906260529271607172617251903150312130))).map Grid.toRows)
private def box17503_13_gram2094_run24 : Option (Grid 11) := box17503_13_gram2094_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2094_run24_eq : (box17503_13_gram2094_run16.bind (run row17503Orientation.signs 8 0x906260529271607172617251903150312130)) = box17503_13_gram2094_run24 := by decide +kernel

private def box17503_13_gram2094_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2094_run24.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_13_gram2094_run32 : Option (Grid 11) := box17503_13_gram2094_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2094_run32_eq : (box17503_13_gram2094_run24.bind (run row17503Orientation.signs 1 0x9062)) = box17503_13_gram2094_run32 := by decide +kernel

private theorem box17503_13_gram2094_run : box17503_13_gram2092_right.bind (run row17503Orientation.signs 33 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a170a1a981a681a38193814381a0818031) = box17503_13_gram2094_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a170a1a981a681a38193814381a0818031 box17503_13_gram2094_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a1 box17503_13_gram2094_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7 box17503_13_gram2094_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x906260529271607172617251903150312130 box17503_13_gram2094_run24_eq (box17503_13_gram2094_run32_eq))))

def box17503_13_gram2094 : Tree 11 := .close 33 0x90626052927160717261725190315031213075a893a853a891a861a851a8659886a7329591a451a454a392a39783708387a170a1a981a681a38193814381a0818031
private theorem box17503_13_gram2094_checked : box17503_13_gram2094.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2092_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2094_run (by decide +kernel)

def box17503_13_gram2092 : Tree 11 := .split 60 0x659861946084605286716480659861946084605286716480659861946084605286716480659861946052867164806598619460848671a251648051a461946084605254a16480659851986052849195a86598a941903195a891a4a94191a4a94153a891a861a850a886a791a4718387a184a1a981a381a081 1 8 (164169362333132) box17503_13_gram2093 box17503_13_gram2094
private theorem box17503_13_gram2092_checked : box17503_13_gram2092.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2091_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2092_run box17503_13_gram2092_left_eq box17503_13_gram2092_right_eq box17503_13_gram2093_checked box17503_13_gram2094_checked

private def box17503_13_gram2095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2091_right.bind (run row17503Orientation.signs 2 0x903186a7))).map Grid.toRows)
private def box17503_13_gram2095_run0 : Option (Grid 11) := box17503_13_gram2095_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2095_run0_eq : (box17503_13_gram2091_right.bind (run row17503Orientation.signs 2 0x903186a7)) = box17503_13_gram2095_run0 := by decide +kernel

private theorem box17503_13_gram2095_run : box17503_13_gram2091_right.bind (run row17503Orientation.signs 2 0x903186a7) = box17503_13_gram2095_run0 :=
  box17503_13_gram2095_run0_eq

private def box17503_13_gram2095_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2095_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram2095_left : Option (Grid 11) := box17503_13_gram2095_leftRows.map Grid.ofRows
private theorem box17503_13_gram2095_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2095_run0 0 0 1 8 (164169362333132) false = box17503_13_gram2095_left := by decide +kernel

private def box17503_13_gram2095_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2095_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram2095_right : Option (Grid 11) := box17503_13_gram2095_rightRows.map Grid.ofRows
private theorem box17503_13_gram2095_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2095_run0 0 0 1 8 (164169362333132) true = box17503_13_gram2095_right := by decide +kernel

private def box17503_13_gram2096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2095_left.bind (run row17503Orientation.signs 6 0x605250a871838491a0818031))).map Grid.toRows)
private def box17503_13_gram2096_run0 : Option (Grid 11) := box17503_13_gram2096_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2096_run0_eq : (box17503_13_gram2095_left.bind (run row17503Orientation.signs 6 0x605250a871838491a0818031)) = box17503_13_gram2096_run0 := by decide +kernel

private theorem box17503_13_gram2096_run : box17503_13_gram2095_left.bind (run row17503Orientation.signs 6 0x605250a871838491a0818031) = box17503_13_gram2096_run0 :=
  box17503_13_gram2096_run0_eq

private def box17503_13_gram2096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2096_run0 0 0 1 10 (156913523330730) false).map Grid.toRows)
private def box17503_13_gram2096_left : Option (Grid 11) := box17503_13_gram2096_leftRows.map Grid.ofRows
private theorem box17503_13_gram2096_left_eq : splitChild? row17503Orientation.signs box17503_13_gram2096_run0 0 0 1 10 (156913523330730) false = box17503_13_gram2096_left := by decide +kernel

private def box17503_13_gram2096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram2096_run0 0 0 1 10 (156913523330730) true).map Grid.toRows)
private def box17503_13_gram2096_right : Option (Grid 11) := box17503_13_gram2096_rightRows.map Grid.ofRows
private theorem box17503_13_gram2096_right_eq : splitChild? row17503Orientation.signs box17503_13_gram2096_run0 0 0 1 10 (156913523330730) true = box17503_13_gram2096_right := by decide +kernel

private def box17503_13_gram2097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2096_left.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a851a850a891a484a140a1a381a081a941))).map Grid.toRows)
private def box17503_13_gram2097_run0 : Option (Grid 11) := box17503_13_gram2097_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run0_eq : (box17503_13_gram2096_left.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a851a850a891a484a140a1a381a081a941)) = box17503_13_gram2097_run0 := by decide +kernel

private def box17503_13_gram2097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run0.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a8))).map Grid.toRows)
private def box17503_13_gram2097_run8 : Option (Grid 11) := box17503_13_gram2097_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run8_eq : (box17503_13_gram2097_run0.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a8)) = box17503_13_gram2097_run8 := by decide +kernel

private def box17503_13_gram2097_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run8.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943))).map Grid.toRows)
private def box17503_13_gram2097_run16 : Option (Grid 11) := box17503_13_gram2097_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run16_eq : (box17503_13_gram2097_run8.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943)) = box17503_13_gram2097_run16 := by decide +kernel

private def box17503_13_gram2097_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run16.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a2516480))).map Grid.toRows)
private def box17503_13_gram2097_run24 : Option (Grid 11) := box17503_13_gram2097_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run24_eq : (box17503_13_gram2097_run16.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a2516480)) = box17503_13_gram2097_run24 := by decide +kernel

private def box17503_13_gram2097_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run24.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a84296))).map Grid.toRows)
private def box17503_13_gram2097_run32 : Option (Grid 11) := box17503_13_gram2097_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run32_eq : (box17503_13_gram2097_run24.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a84296)) = box17503_13_gram2097_run32 := by decide +kernel

private def box17503_13_gram2097_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run32.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a28592854253648082403240))).map Grid.toRows)
private def box17503_13_gram2097_run40 : Option (Grid 11) := box17503_13_gram2097_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run40_eq : (box17503_13_gram2097_run32.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a842968295a28592854253648082403240)) = box17503_13_gram2097_run40 := by decide +kernel

private def box17503_13_gram2097_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run40.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a8))).map Grid.toRows)
private def box17503_13_gram2097_run48 : Option (Grid 11) := box17503_13_gram2097_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run48_eq : (box17503_13_gram2097_run40.bind (run row17503Orientation.signs 8 0x809490524052504292a1a251a24121808240213032a8)) = box17503_13_gram2097_run48 := by decide +kernel

private def box17503_13_gram2097_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2097_run48.bind (run row17503Orientation.signs 3 0x809490524052))).map Grid.toRows)
private def box17503_13_gram2097_run56 : Option (Grid 11) := box17503_13_gram2097_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2097_run56_eq : (box17503_13_gram2097_run48.bind (run row17503Orientation.signs 3 0x809490524052)) = box17503_13_gram2097_run56 := by decide +kernel

private theorem box17503_13_gram2097_run : box17503_13_gram2096_left.bind (run row17503Orientation.signs 59 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a851a850a891a484a140a1a381a081a941) = box17503_13_gram2097_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a851a850a891a484a140a1a381a081a941 box17503_13_gram2097_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a8 box17503_13_gram2097_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943 box17503_13_gram2097_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a2516480 box17503_13_gram2097_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a84296 box17503_13_gram2097_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x809490524052504292a1a251a24121808240213032a842968295a28592854253648082403240 box17503_13_gram2097_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x809490524052504292a1a251a24121808240213032a8 box17503_13_gram2097_run48_eq (box17503_13_gram2097_run56_eq)))))))

def box17503_13_gram2097 : Tree 11 := .close 59 0x809490524052504292a1a251a24121808240213032a842968295a2859285425364808240324095a84296924386714251648093a8429682a561946084a94392a18671a251648021506120321093a891a451a46194a943605254a1938143816480215064a953a851a850a891a484a140a1a381a081a941
private theorem box17503_13_gram2097_checked : box17503_13_gram2097.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2096_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2097_run (by decide +kernel)

private def box17503_13_gram2098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2096_right.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_13_gram2098_run0 : Option (Grid 11) := box17503_13_gram2098_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2098_run0_eq : (box17503_13_gram2096_right.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031)) = box17503_13_gram2098_run0 := by decide +kernel

private def box17503_13_gram2098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2098_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a4))).map Grid.toRows)
private def box17503_13_gram2098_run8 : Option (Grid 11) := box17503_13_gram2098_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2098_run8_eq : (box17503_13_gram2098_run0.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a4)) = box17503_13_gram2098_run8 := by decide +kernel

private def box17503_13_gram2098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2098_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480))).map Grid.toRows)
private def box17503_13_gram2098_run16 : Option (Grid 11) := box17503_13_gram2098_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2098_run16_eq : (box17503_13_gram2098_run8.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480)) = box17503_13_gram2098_run16 := by decide +kernel

private def box17503_13_gram2098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2098_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a1))).map Grid.toRows)
private def box17503_13_gram2098_run24 : Option (Grid 11) := box17503_13_gram2098_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2098_run24_eq : (box17503_13_gram2098_run16.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a1)) = box17503_13_gram2098_run24 := by decide +kernel

private def box17503_13_gram2098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2098_run24.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480))).map Grid.toRows)
private def box17503_13_gram2098_run32 : Option (Grid 11) := box17503_13_gram2098_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2098_run32_eq : (box17503_13_gram2098_run24.bind (run row17503Orientation.signs 8 0x842082a942968295a28592a382a3a293a2534253a943938143816480)) = box17503_13_gram2098_run32 := by decide +kernel

private def box17503_13_gram2098_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2098_run32.bind (run row17503Orientation.signs 6 0x842082a942968295a28592a3))).map Grid.toRows)
private def box17503_13_gram2098_run40 : Option (Grid 11) := box17503_13_gram2098_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2098_run40_eq : (box17503_13_gram2098_run32.bind (run row17503Orientation.signs 6 0x842082a942968295a28592a3)) = box17503_13_gram2098_run40 := by decide +kernel

private theorem box17503_13_gram2098_run : box17503_13_gram2096_right.bind (run row17503Orientation.signs 46 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031) = box17503_13_gram2098_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031 box17503_13_gram2098_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a4 box17503_13_gram2098_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480 box17503_13_gram2098_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a1 box17503_13_gram2098_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x842082a942968295a28592a382a3a293a2534253a943938143816480 box17503_13_gram2098_run32_eq (box17503_13_gram2098_run40_eq)))))

def box17503_13_gram2098 : Tree 11 := .close 46 0x842082a942968295a28592a382a3a293a2534253a943938143816480324095a886a7a6974296605284a154a192a1849197814351a2514251a9416480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031
private theorem box17503_13_gram2098_checked : box17503_13_gram2098.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2096_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2098_run (by decide +kernel)

def box17503_13_gram2096 : Tree 11 := .split 6 0x605250a871838491a0818031 1 10 (156913523330730) box17503_13_gram2097 box17503_13_gram2098
private theorem box17503_13_gram2096_checked : box17503_13_gram2096.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2095_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2096_run box17503_13_gram2096_left_eq box17503_13_gram2096_right_eq box17503_13_gram2097_checked box17503_13_gram2098_checked

private def box17503_13_gram2099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2095_right.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a851a850a887a184a1a381a08184318031))).map Grid.toRows)
private def box17503_13_gram2099_run0 : Option (Grid 11) := box17503_13_gram2099_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run0_eq : (box17503_13_gram2095_right.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a851a850a887a184a1a381a08184318031)) = box17503_13_gram2099_run0 := by decide +kernel

private def box17503_13_gram2099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a8))).map Grid.toRows)
private def box17503_13_gram2099_run8 : Option (Grid 11) := box17503_13_gram2099_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run8_eq : (box17503_13_gram2099_run0.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a8)) = box17503_13_gram2099_run8 := by decide +kernel

private def box17503_13_gram2099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a4))).map Grid.toRows)
private def box17503_13_gram2099_run16 : Option (Grid 11) := box17503_13_gram2099_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run16_eq : (box17503_13_gram2099_run8.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a4)) = box17503_13_gram2099_run16 := by decide +kernel

private def box17503_13_gram2099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251))).map Grid.toRows)
private def box17503_13_gram2099_run24 : Option (Grid 11) := box17503_13_gram2099_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run24_eq : (box17503_13_gram2099_run16.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251)) = box17503_13_gram2099_run24 := by decide +kernel

private def box17503_13_gram2099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194))).map Grid.toRows)
private def box17503_13_gram2099_run32 : Option (Grid 11) := box17503_13_gram2099_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run32_eq : (box17503_13_gram2099_run24.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194)) = box17503_13_gram2099_run32 := by decide +kernel

private def box17503_13_gram2099_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run32.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130))).map Grid.toRows)
private def box17503_13_gram2099_run40 : Option (Grid 11) := box17503_13_gram2099_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run40_eq : (box17503_13_gram2099_run32.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130)) = box17503_13_gram2099_run40 := by decide +kernel

private def box17503_13_gram2099_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run40.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a4))).map Grid.toRows)
private def box17503_13_gram2099_run48 : Option (Grid 11) := box17503_13_gram2099_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run48_eq : (box17503_13_gram2099_run40.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a4)) = box17503_13_gram2099_run48 := by decide +kernel

private def box17503_13_gram2099_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run48.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a241918021303210))).map Grid.toRows)
private def box17503_13_gram2099_run56 : Option (Grid 11) := box17503_13_gram2099_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run56_eq : (box17503_13_gram2099_run48.bind (run row17503Orientation.signs 8 0x9052504254a192a142a1a2919081a251a941a241918021303210)) = box17503_13_gram2099_run56 := by decide +kernel

private def box17503_13_gram2099_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2099_run56.bind (run row17503Orientation.signs 5 0x9052504254a192a142a1))).map Grid.toRows)
private def box17503_13_gram2099_run64 : Option (Grid 11) := box17503_13_gram2099_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2099_run64_eq : (box17503_13_gram2099_run56.bind (run row17503Orientation.signs 5 0x9052504254a192a142a1)) = box17503_13_gram2099_run64 := by decide +kernel

private theorem box17503_13_gram2099_run : box17503_13_gram2095_right.bind (run row17503Orientation.signs 69 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a851a850a887a184a1a381a08184318031) = box17503_13_gram2099_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a851a850a887a184a1a381a08184318031 box17503_13_gram2099_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a8 box17503_13_gram2099_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a4 box17503_13_gram2099_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251 box17503_13_gram2099_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194 box17503_13_gram2099_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130 box17503_13_gram2099_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a4 box17503_13_gram2099_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x9052504254a192a142a1a2919081a251a941a241918021303210 box17503_13_gram2099_run56_eq (box17503_13_gram2099_run64_eq))))))))

def box17503_13_gram2099 : Tree 11 := .close 69 0x9052504254a192a142a1a2919081a251a941a24191802130321032a851985098429682a58295a28591a490626052927172616451a25165212130321097a895a832a86598829551a46194608492a354a1849193816571a2517251a9416480215095a8519886a7a69791a451a4605275a154a19781a94191a861a851a850a887a184a1a381a08184318031
private theorem box17503_13_gram2099_checked : box17503_13_gram2099.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2095_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2099_run (by decide +kernel)

def box17503_13_gram2095 : Tree 11 := .split 2 0x903186a7 1 8 (164169362333132) box17503_13_gram2096 box17503_13_gram2099
private theorem box17503_13_gram2095_checked : box17503_13_gram2095.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2091_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2095_run box17503_13_gram2095_left_eq box17503_13_gram2095_right_eq box17503_13_gram2096_checked box17503_13_gram2099_checked

def box17503_13_gram2091 : Tree 11 := .split 3 0x95a340a1a031 8 10 (-88835589508002) box17503_13_gram2092 box17503_13_gram2095
private theorem box17503_13_gram2091_checked : box17503_13_gram2091.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2090_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2091_run box17503_13_gram2091_left_eq box17503_13_gram2091_right_eq box17503_13_gram2092_checked box17503_13_gram2095_checked

private def box17503_13_gram2100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2090_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a495a3718387a184a140a1a081a941a031))).map Grid.toRows)
private def box17503_13_gram2100_run0 : Option (Grid 11) := box17503_13_gram2100_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run0_eq : (box17503_13_gram2090_right.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a495a3718387a184a140a1a081a941a031)) = box17503_13_gram2100_run0 := by decide +kernel

private def box17503_13_gram2100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a4))).map Grid.toRows)
private def box17503_13_gram2100_run8 : Option (Grid 11) := box17503_13_gram2100_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run8_eq : (box17503_13_gram2100_run0.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a4)) = box17503_13_gram2100_run8 := by decide +kernel

private def box17503_13_gram2100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781))).map Grid.toRows)
private def box17503_13_gram2100_run16 : Option (Grid 11) := box17503_13_gram2100_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run16_eq : (box17503_13_gram2100_run8.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781)) = box17503_13_gram2100_run16 := by decide +kernel

private def box17503_13_gram2100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7))).map Grid.toRows)
private def box17503_13_gram2100_run24 : Option (Grid 11) := box17503_13_gram2100_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run24_eq : (box17503_13_gram2100_run16.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7)) = box17503_13_gram2100_run24 := by decide +kernel

private def box17503_13_gram2100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194))).map Grid.toRows)
private def box17503_13_gram2100_run32 : Option (Grid 11) := box17503_13_gram2100_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run32_eq : (box17503_13_gram2100_run24.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194)) = box17503_13_gram2100_run32 := by decide +kernel

private def box17503_13_gram2100_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491))).map Grid.toRows)
private def box17503_13_gram2100_run40 : Option (Grid 11) := box17503_13_gram2100_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run40_eq : (box17503_13_gram2100_run32.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491)) = box17503_13_gram2100_run40 := by decide +kernel

private def box17503_13_gram2100_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a18491938143818671425164802150))).map Grid.toRows)
private def box17503_13_gram2100_run48 : Option (Grid 11) := box17503_13_gram2100_run48Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run48_eq : (box17503_13_gram2100_run40.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a18491938143818671425164802150)) = box17503_13_gram2100_run48 := by decide +kernel

private def box17503_13_gram2100_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a49243648032404296924343818671425164803210429661949243))).map Grid.toRows)
private def box17503_13_gram2100_run56 : Option (Grid 11) := box17503_13_gram2100_run56Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run56_eq : (box17503_13_gram2100_run48.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a49243648032404296924343818671425164803210429661949243)) = box17503_13_gram2100_run56 := by decide +kernel

private def box17503_13_gram2100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run56.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a492436480324042969243))).map Grid.toRows)
private def box17503_13_gram2100_run64 : Option (Grid 11) := box17503_13_gram2100_run64Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run64_eq : (box17503_13_gram2100_run56.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a25132402130429651a492436480324042969243)) = box17503_13_gram2100_run64 := by decide +kernel

private def box17503_13_gram2100_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run64.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a2513240))).map Grid.toRows)
private def box17503_13_gram2100_run72 : Option (Grid 11) := box17503_13_gram2100_run72Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run72_eq : (box17503_13_gram2100_run64.bind (run row17503Orientation.signs 8 0x312032a921a9a28582a3a293a253a2513240)) = box17503_13_gram2100_run72 := by decide +kernel

private def box17503_13_gram2100_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2100_run72.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_13_gram2100_run80 : Option (Grid 11) := box17503_13_gram2100_run80Rows.map Grid.ofRows
private theorem box17503_13_gram2100_run80_eq : (box17503_13_gram2100_run72.bind (run row17503Orientation.signs 1 0x3120)) = box17503_13_gram2100_run80 := by decide +kernel

private theorem box17503_13_gram2100_run : box17503_13_gram2090_right.bind (run row17503Orientation.signs 81 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a495a3718387a184a140a1a081a941a031) = box17503_13_gram2100_run80 :=
  run_from_eq row17503Orientation.signs 8 73 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a495a3718387a184a140a1a081a941a031 box17503_13_gram2100_run0_eq (run_from_eq row17503Orientation.signs 8 65 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a4 box17503_13_gram2100_run8_eq (run_from_eq row17503Orientation.signs 8 57 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781 box17503_13_gram2100_run16_eq (run_from_eq row17503Orientation.signs 8 49 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7 box17503_13_gram2100_run24_eq (run_from_eq row17503Orientation.signs 8 41 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194 box17503_13_gram2100_run32_eq (run_from_eq row17503Orientation.signs 8 33 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491 box17503_13_gram2100_run40_eq (run_from_eq row17503Orientation.signs 8 25 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a18491938143818671425164802150 box17503_13_gram2100_run48_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a921a9a28582a3a293a253a25132402130429651a49243648032404296924343818671425164803210429661949243 box17503_13_gram2100_run56_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a921a9a28582a3a293a253a25132402130429651a492436480324042969243 box17503_13_gram2100_run64_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a921a9a28582a3a293a253a2513240 box17503_13_gram2100_run72_eq (box17503_13_gram2100_run80_eq))))))))))

def box17503_13_gram2100 : Tree 11 := .close 81 0x312032a921a9a28582a3a293a253a25132402130429651a4924364803240429692434381867142516480321042966194924354a184919381438186714251648021503210429691a451a46194608454a18491927172516480215097a8867151a46194608475a154a1a941648053a8519886a7a69791a451a46084605254a184919781a941a31091a861a850a886a791a451a495a3718387a184a140a1a081a941a031
private theorem box17503_13_gram2100_checked : box17503_13_gram2100.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2090_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2100_run (by decide +kernel)

def box17503_13_gram2090 : Tree 11 := .split 7 0x503153a8a37171839381a0818031 1 10 (163102426405524) box17503_13_gram2091 box17503_13_gram2100
private theorem box17503_13_gram2090_checked : box17503_13_gram2090.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2089_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2090_run box17503_13_gram2090_left_eq box17503_13_gram2090_right_eq box17503_13_gram2091_checked box17503_13_gram2100_checked

private def box17503_13_gram2101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2089_right.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a850a8a19891a450a1a981a381a0818031))).map Grid.toRows)
private def box17503_13_gram2101_run0 : Option (Grid 11) := box17503_13_gram2101_run0Rows.map Grid.ofRows
private theorem box17503_13_gram2101_run0_eq : (box17503_13_gram2089_right.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a850a8a19891a450a1a981a381a0818031)) = box17503_13_gram2101_run0 := by decide +kernel

private def box17503_13_gram2101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2101_run0.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a8))).map Grid.toRows)
private def box17503_13_gram2101_run8 : Option (Grid 11) := box17503_13_gram2101_run8Rows.map Grid.ofRows
private theorem box17503_13_gram2101_run8_eq : (box17503_13_gram2101_run0.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a8)) = box17503_13_gram2101_run8 := by decide +kernel

private def box17503_13_gram2101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2101_run8.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381))).map Grid.toRows)
private def box17503_13_gram2101_run16 : Option (Grid 11) := box17503_13_gram2101_run16Rows.map Grid.ofRows
private theorem box17503_13_gram2101_run16_eq : (box17503_13_gram2101_run8.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381)) = box17503_13_gram2101_run16 := by decide +kernel

private def box17503_13_gram2101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2101_run16.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a9))).map Grid.toRows)
private def box17503_13_gram2101_run24 : Option (Grid 11) := box17503_13_gram2101_run24Rows.map Grid.ofRows
private theorem box17503_13_gram2101_run24_eq : (box17503_13_gram2101_run16.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a9)) = box17503_13_gram2101_run24 := by decide +kernel

private def box17503_13_gram2101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2101_run24.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a3))).map Grid.toRows)
private def box17503_13_gram2101_run32 : Option (Grid 11) := box17503_13_gram2101_run32Rows.map Grid.ofRows
private theorem box17503_13_gram2101_run32_eq : (box17503_13_gram2101_run24.bind (run row17503Orientation.signs 8 0xa29192717261a251a2412130321032a9a198429691a4619492a3)) = box17503_13_gram2101_run32 := by decide +kernel

private def box17503_13_gram2101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram2101_run32.bind (run row17503Orientation.signs 5 0xa29192717261a251a241))).map Grid.toRows)
private def box17503_13_gram2101_run40 : Option (Grid 11) := box17503_13_gram2101_run40Rows.map Grid.ofRows
private theorem box17503_13_gram2101_run40_eq : (box17503_13_gram2101_run32.bind (run row17503Orientation.signs 5 0xa29192717261a251a241)) = box17503_13_gram2101_run40 := by decide +kernel

private theorem box17503_13_gram2101_run : box17503_13_gram2089_right.bind (run row17503Orientation.signs 45 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a850a8a19891a450a1a981a381a0818031) = box17503_13_gram2101_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a850a8a19891a450a1a981a381a0818031 box17503_13_gram2101_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a8 box17503_13_gram2101_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381 box17503_13_gram2101_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a9 box17503_13_gram2101_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa29192717261a251a2412130321032a9a198429691a4619492a3 box17503_13_gram2101_run32_eq (box17503_13_gram2101_run40_eq)))))

def box17503_13_gram2101 : Tree 11 := .close 45 0xa29192717261a251a2412130321032a9a198429691a4619492a397a19381a251a94121a0a310a21064a981a9a198519891a451a454a343919381a251a941a0312150a31053a891a851a850a8a19891a450a1a981a381a0818031
private theorem box17503_13_gram2101_checked : box17503_13_gram2101.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2089_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram2101_run (by decide +kernel)

def box17503_13_gram2089 : Tree 11 := .split 12 0x51a454a191a451a454a1a941519891a451a4a94191a887a1 1 8 (176191523173517) box17503_13_gram2090 box17503_13_gram2101
theorem box17503_13_gram2089_checked : box17503_13_gram2089.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram2088_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram2089_run box17503_13_gram2089_left_eq box17503_13_gram2089_right_eq box17503_13_gram2090_checked box17503_13_gram2101_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
