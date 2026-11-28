module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram2277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2276_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a941519891a4a94191a887a1))).map Grid.toRows)
private def box17503_14_gram2277_run0 : Option (Grid 11) := box17503_14_gram2277_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2277_run0_eq : (box17503_14_gram2276_left.bind (run row17503Orientation.signs 8 0x91a451a454a1a941519891a4a94191a887a1)) = box17503_14_gram2277_run0 := by decide +kernel

private def box17503_14_gram2277_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2277_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram2277_run8 : Option (Grid 11) := box17503_14_gram2277_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2277_run8_eq : (box17503_14_gram2277_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram2277_run8 := by decide +kernel

private theorem box17503_14_gram2277_run : box17503_14_gram2276_left.bind (run row17503Orientation.signs 9 0x91a451a454a1a941519891a4a94191a887a1) = box17503_14_gram2277_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a451a454a1a941519891a4a94191a887a1 box17503_14_gram2277_run0_eq (box17503_14_gram2277_run8_eq)

private def box17503_14_gram2277_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2277_run8 0 0 1 8 (176708850399454) false).map Grid.toRows)
private def box17503_14_gram2277_left : Option (Grid 11) := box17503_14_gram2277_leftRows.map Grid.ofRows
private theorem box17503_14_gram2277_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2277_run8 0 0 1 8 (176708850399454) false = box17503_14_gram2277_left := by decide +kernel

private def box17503_14_gram2277_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2277_run8 0 0 1 8 (176708850399454) true).map Grid.toRows)
private def box17503_14_gram2277_right : Option (Grid 11) := box17503_14_gram2277_rightRows.map Grid.ofRows
private theorem box17503_14_gram2277_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2277_run8 0 0 1 8 (176708850399454) true = box17503_14_gram2277_right := by decide +kernel

private def box17503_14_gram2278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2277_left.bind (run row17503Orientation.signs 6 0x503153a8a3717183a0818031))).map Grid.toRows)
private def box17503_14_gram2278_run0 : Option (Grid 11) := box17503_14_gram2278_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2278_run0_eq : (box17503_14_gram2277_left.bind (run row17503Orientation.signs 6 0x503153a8a3717183a0818031)) = box17503_14_gram2278_run0 := by decide +kernel

private theorem box17503_14_gram2278_run : box17503_14_gram2277_left.bind (run row17503Orientation.signs 6 0x503153a8a3717183a0818031) = box17503_14_gram2278_run0 :=
  box17503_14_gram2278_run0_eq

private def box17503_14_gram2278_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2278_run0 0 0 1 10 (163680793849423) false).map Grid.toRows)
private def box17503_14_gram2278_left : Option (Grid 11) := box17503_14_gram2278_leftRows.map Grid.ofRows
private theorem box17503_14_gram2278_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2278_run0 0 0 1 10 (163680793849423) false = box17503_14_gram2278_left := by decide +kernel

private def box17503_14_gram2278_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2278_run0 0 0 1 10 (163680793849423) true).map Grid.toRows)
private def box17503_14_gram2278_right : Option (Grid 11) := box17503_14_gram2278_rightRows.map Grid.ofRows
private theorem box17503_14_gram2278_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2278_run0 0 0 1 10 (163680793849423) true = box17503_14_gram2278_right := by decide +kernel

private def box17503_14_gram2279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2278_left.bind (run row17503Orientation.signs 4 0x95a3938140a1a031))).map Grid.toRows)
private def box17503_14_gram2279_run0 : Option (Grid 11) := box17503_14_gram2279_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2279_run0_eq : (box17503_14_gram2278_left.bind (run row17503Orientation.signs 4 0x95a3938140a1a031)) = box17503_14_gram2279_run0 := by decide +kernel

private theorem box17503_14_gram2279_run : box17503_14_gram2278_left.bind (run row17503Orientation.signs 4 0x95a3938140a1a031) = box17503_14_gram2279_run0 :=
  box17503_14_gram2279_run0_eq

private def box17503_14_gram2279_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2279_run0 0 0 8 10 (-89710961707705) false).map Grid.toRows)
private def box17503_14_gram2279_left : Option (Grid 11) := box17503_14_gram2279_leftRows.map Grid.ofRows
private theorem box17503_14_gram2279_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2279_run0 0 0 8 10 (-89710961707705) false = box17503_14_gram2279_left := by decide +kernel

private def box17503_14_gram2279_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2279_run0 0 0 8 10 (-89710961707705) true).map Grid.toRows)
private def box17503_14_gram2279_right : Option (Grid 11) := box17503_14_gram2279_rightRows.map Grid.ofRows
private theorem box17503_14_gram2279_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2279_run0 0 0 8 10 (-89710961707705) true = box17503_14_gram2279_right := by decide +kernel

private def box17503_14_gram2280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2279_left.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a850a886a791a487a184a1a981a381a081))).map Grid.toRows)
private def box17503_14_gram2280_run0 : Option (Grid 11) := box17503_14_gram2280_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run0_eq : (box17503_14_gram2279_left.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a850a886a791a487a184a1a981a381a081)) = box17503_14_gram2280_run0 := by decide +kernel

private def box17503_14_gram2280_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_run0.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a8))).map Grid.toRows)
private def box17503_14_gram2280_run8 : Option (Grid 11) := box17503_14_gram2280_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run8_eq : (box17503_14_gram2280_run0.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a8)) = box17503_14_gram2280_run8 := by decide +kernel

private def box17503_14_gram2280_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_run8.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198))).map Grid.toRows)
private def box17503_14_gram2280_run16 : Option (Grid 11) := box17503_14_gram2280_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run16_eq : (box17503_14_gram2280_run8.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198)) = box17503_14_gram2280_run16 := by decide +kernel

private def box17503_14_gram2280_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_run16.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a46194))).map Grid.toRows)
private def box17503_14_gram2280_run24 : Option (Grid 11) := box17503_14_gram2280_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run24_eq : (box17503_14_gram2280_run16.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a46194)) = box17503_14_gram2280_run24 := by decide +kernel

private def box17503_14_gram2280_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_run24.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a19031))).map Grid.toRows)
private def box17503_14_gram2280_run32 : Option (Grid 11) := box17503_14_gram2280_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run32_eq : (box17503_14_gram2280_run24.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a19031)) = box17503_14_gram2280_run32 := by decide +kernel

private def box17503_14_gram2280_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_run32.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a251))).map Grid.toRows)
private def box17503_14_gram2280_run40 : Option (Grid 11) := box17503_14_gram2280_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run40_eq : (box17503_14_gram2280_run32.bind (run row17503Orientation.signs 8 0x4296648060526598608486a9a68186719271a251)) = box17503_14_gram2280_run40 := by decide +kernel

private def box17503_14_gram2280_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_run40.bind (run row17503Orientation.signs 2 0x42966480))).map Grid.toRows)
private def box17503_14_gram2280_run48 : Option (Grid 11) := box17503_14_gram2280_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2280_run48_eq : (box17503_14_gram2280_run40.bind (run row17503Orientation.signs 2 0x42966480)) = box17503_14_gram2280_run48 := by decide +kernel

private theorem box17503_14_gram2280_run : box17503_14_gram2279_left.bind (run row17503Orientation.signs 50 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a850a886a791a487a184a1a981a381a081) = box17503_14_gram2280_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a850a886a791a487a184a1a981a381a081 box17503_14_gram2280_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a8 box17503_14_gram2280_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198 box17503_14_gram2280_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a46194 box17503_14_gram2280_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a19031 box17503_14_gram2280_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x4296648060526598608486a9a68186719271a251 box17503_14_gram2280_run40_eq (box17503_14_gram2280_run48_eq))))))

private def box17503_14_gram2280_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2280_run48 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2280_left : Option (Grid 11) := box17503_14_gram2280_leftRows.map Grid.ofRows
private theorem box17503_14_gram2280_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2280_run48 0 0 1 8 (164730420639040) false = box17503_14_gram2280_left := by decide +kernel

private def box17503_14_gram2280_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2280_run48 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2280_right : Option (Grid 11) := box17503_14_gram2280_rightRows.map Grid.ofRows
private theorem box17503_14_gram2280_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2280_run48 0 0 1 8 (164730420639040) true = box17503_14_gram2280_right := by decide +kernel

private def box17503_14_gram2281_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_left.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a18491a681a38193814381a08190818031))).map Grid.toRows)
private def box17503_14_gram2281_run0 : Option (Grid 11) := box17503_14_gram2281_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run0_eq : (box17503_14_gram2280_left.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a18491a681a38193814381a08190818031)) = box17503_14_gram2281_run0 := by decide +kernel

private def box17503_14_gram2281_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2281_run0.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a1))).map Grid.toRows)
private def box17503_14_gram2281_run8 : Option (Grid 11) := box17503_14_gram2281_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run8_eq : (box17503_14_gram2281_run0.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a1)) = box17503_14_gram2281_run8 := by decide +kernel

private def box17503_14_gram2281_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2281_run8.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a8))).map Grid.toRows)
private def box17503_14_gram2281_run16 : Option (Grid 11) := box17503_14_gram2281_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run16_eq : (box17503_14_gram2281_run8.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a8)) = box17503_14_gram2281_run16 := by decide +kernel

private def box17503_14_gram2281_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2281_run16.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a340939243906260524381927172514251))).map Grid.toRows)
private def box17503_14_gram2281_run24 : Option (Grid 11) := box17503_14_gram2281_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run24_eq : (box17503_14_gram2281_run16.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a340939243906260524381927172514251)) = box17503_14_gram2281_run24 := by decide +kernel

private def box17503_14_gram2281_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2281_run24.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3))).map Grid.toRows)
private def box17503_14_gram2281_run32 : Option (Grid 11) := box17503_14_gram2281_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run32_eq : (box17503_14_gram2281_run24.bind (run row17503Orientation.signs 8 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3)) = box17503_14_gram2281_run32 := by decide +kernel

private def box17503_14_gram2281_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2281_run32.bind (run row17503Orientation.signs 8 0x629192719761726172519180618021808240423021308620))).map Grid.toRows)
private def box17503_14_gram2281_run40 : Option (Grid 11) := box17503_14_gram2281_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run40_eq : (box17503_14_gram2281_run32.bind (run row17503Orientation.signs 8 0x629192719761726172519180618021808240423021308620)) = box17503_14_gram2281_run40 := by decide +kernel

private def box17503_14_gram2281_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2281_run40.bind (run row17503Orientation.signs 4 0x6291927197617261))).map Grid.toRows)
private def box17503_14_gram2281_run48 : Option (Grid 11) := box17503_14_gram2281_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2281_run48_eq : (box17503_14_gram2281_run40.bind (run row17503Orientation.signs 4 0x6291927197617261)) = box17503_14_gram2281_run48 := by decide +kernel

private theorem box17503_14_gram2281_run : box17503_14_gram2280_left.bind (run row17503Orientation.signs 52 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a18491a681a38193814381a08190818031) = box17503_14_gram2281_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a18491a681a38193814381a08190818031 box17503_14_gram2281_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a1 box17503_14_gram2281_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a8 box17503_14_gram2281_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a340939243906260524381927172514251 box17503_14_gram2281_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3 box17503_14_gram2281_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x629192719761726172519180618021808240423021308620 box17503_14_gram2281_run40_eq (box17503_14_gram2281_run48_eq))))))

def box17503_14_gram2281 : Tree 11 := .close 52 0x62919271976172617251918061802180824042302130862086a9429640968295a6856094325454a3409392439062605243819271725142513251652164802150652086a993a853a850a851984296608454a37183924384a18491a681a38193814381a08190818031
private theorem box17503_14_gram2281_checked : box17503_14_gram2281.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2280_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2281_run (by decide +kernel)

private def box17503_14_gram2282_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2280_right.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491a981a681a38193814381a08184318031))).map Grid.toRows)
private def box17503_14_gram2282_run0 : Option (Grid 11) := box17503_14_gram2282_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2282_run0_eq : (box17503_14_gram2280_right.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491a981a681a38193814381a08184318031)) = box17503_14_gram2282_run0 := by decide +kernel

private def box17503_14_gram2282_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2282_run0.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491))).map Grid.toRows)
private def box17503_14_gram2282_run8 : Option (Grid 11) := box17503_14_gram2282_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2282_run8_eq : (box17503_14_gram2282_run0.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491)) = box17503_14_gram2282_run8 := by decide +kernel

private def box17503_14_gram2282_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2282_run8.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4))).map Grid.toRows)
private def box17503_14_gram2282_run16 : Option (Grid 11) := box17503_14_gram2282_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2282_run16_eq : (box17503_14_gram2282_run8.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4)) = box17503_14_gram2282_run16 := by decide +kernel

private def box17503_14_gram2282_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2282_run16.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a8))).map Grid.toRows)
private def box17503_14_gram2282_run24 : Option (Grid 11) := box17503_14_gram2282_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2282_run24_eq : (box17503_14_gram2282_run16.bind (run row17503Orientation.signs 8 0x90525042927197617261903150316180213086a995a893a8)) = box17503_14_gram2282_run24 := by decide +kernel

private def box17503_14_gram2282_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2282_run24.bind (run row17503Orientation.signs 4 0x9052504292719761))).map Grid.toRows)
private def box17503_14_gram2282_run32 : Option (Grid 11) := box17503_14_gram2282_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2282_run32_eq : (box17503_14_gram2282_run24.bind (run row17503Orientation.signs 4 0x9052504292719761)) = box17503_14_gram2282_run32 := by decide +kernel

private theorem box17503_14_gram2282_run : box17503_14_gram2280_right.bind (run row17503Orientation.signs 36 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491a981a681a38193814381a08184318031) = box17503_14_gram2282_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491a981a681a38193814381a08184318031 box17503_14_gram2282_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491 box17503_14_gram2282_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4 box17503_14_gram2282_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x90525042927197617261903150316180213086a995a893a8 box17503_14_gram2282_run24_eq (box17503_14_gram2282_run32_eq))))

def box17503_14_gram2282 : Tree 11 := .close 36 0x90525042927197617261903150316180213086a995a893a853a891a861a851a84296329591a451a4608454a392a3605284a150a140a18491a981a681a38193814381a08184318031
private theorem box17503_14_gram2282_checked : box17503_14_gram2282.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2280_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2282_run (by decide +kernel)

def box17503_14_gram2280 : Tree 11 := .split 50 0x4296648060526598608486a9a68186719271a25172514251321051a4619475a154a190316480215097a895a8867191a451a461946084a9416480605254a1849165985198928591a495a853a8a94175a891a861a850a886a791a487a184a1a981a381a081 1 8 (164730420639040) box17503_14_gram2281 box17503_14_gram2282
private theorem box17503_14_gram2280_checked : box17503_14_gram2280.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2279_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2280_run box17503_14_gram2280_left_eq box17503_14_gram2280_right_eq box17503_14_gram2281_checked box17503_14_gram2282_checked

private def box17503_14_gram2283_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2279_right.bind (run row17503Orientation.signs 4 0x903191a861a886a7))).map Grid.toRows)
private def box17503_14_gram2283_run0 : Option (Grid 11) := box17503_14_gram2283_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2283_run0_eq : (box17503_14_gram2279_right.bind (run row17503Orientation.signs 4 0x903191a861a886a7)) = box17503_14_gram2283_run0 := by decide +kernel

private theorem box17503_14_gram2283_run : box17503_14_gram2279_right.bind (run row17503Orientation.signs 4 0x903191a861a886a7) = box17503_14_gram2283_run0 :=
  box17503_14_gram2283_run0_eq

private def box17503_14_gram2283_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2283_run0 0 0 1 8 (164730420639040) false).map Grid.toRows)
private def box17503_14_gram2283_left : Option (Grid 11) := box17503_14_gram2283_leftRows.map Grid.ofRows
private theorem box17503_14_gram2283_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2283_run0 0 0 1 8 (164730420639040) false = box17503_14_gram2283_left := by decide +kernel

private def box17503_14_gram2283_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2283_run0 0 0 1 8 (164730420639040) true).map Grid.toRows)
private def box17503_14_gram2283_right : Option (Grid 11) := box17503_14_gram2283_rightRows.map Grid.ofRows
private theorem box17503_14_gram2283_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2283_run0 0 0 1 8 (164730420639040) true = box17503_14_gram2283_right := by decide +kernel

private def box17503_14_gram2284_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2283_left.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480605251a850a8718384a18491a0818031))).map Grid.toRows)
private def box17503_14_gram2284_run0 : Option (Grid 11) := box17503_14_gram2284_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2284_run0_eq : (box17503_14_gram2283_left.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480605251a850a8718384a18491a0818031)) = box17503_14_gram2284_run0 := by decide +kernel

private def box17503_14_gram2284_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2284_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480))).map Grid.toRows)
private def box17503_14_gram2284_run8 : Option (Grid 11) := box17503_14_gram2284_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2284_run8_eq : (box17503_14_gram2284_run0.bind (run row17503Orientation.signs 8 0x867161946480867161946480867161946480867161946480)) = box17503_14_gram2284_run8 := by decide +kernel

private def box17503_14_gram2284_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2284_run8.bind (run row17503Orientation.signs 4 0x8671619464808671))).map Grid.toRows)
private def box17503_14_gram2284_run16 : Option (Grid 11) := box17503_14_gram2284_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2284_run16_eq : (box17503_14_gram2284_run8.bind (run row17503Orientation.signs 4 0x8671619464808671)) = box17503_14_gram2284_run16 := by decide +kernel

private theorem box17503_14_gram2284_run : box17503_14_gram2283_left.bind (run row17503Orientation.signs 20 0x867161946480867161946480867161946480867161946480605251a850a8718384a18491a0818031) = box17503_14_gram2284_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x867161946480867161946480867161946480867161946480605251a850a8718384a18491a0818031 box17503_14_gram2284_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x867161946480867161946480867161946480867161946480 box17503_14_gram2284_run8_eq (box17503_14_gram2284_run16_eq))

private def box17503_14_gram2284_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2284_run16 0 0 1 10 (157516641170946) false).map Grid.toRows)
private def box17503_14_gram2284_left : Option (Grid 11) := box17503_14_gram2284_leftRows.map Grid.ofRows
private theorem box17503_14_gram2284_left_eq : splitChild? row17503Orientation.signs box17503_14_gram2284_run16 0 0 1 10 (157516641170946) false = box17503_14_gram2284_left := by decide +kernel

private def box17503_14_gram2284_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram2284_run16 0 0 1 10 (157516641170946) true).map Grid.toRows)
private def box17503_14_gram2284_right : Option (Grid 11) := box17503_14_gram2284_rightRows.map Grid.ofRows
private theorem box17503_14_gram2284_right_eq : splitChild? row17503Orientation.signs box17503_14_gram2284_run16 0 0 1 10 (157516641170946) true = box17503_14_gram2284_right := by decide +kernel

private def box17503_14_gram2285_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2284_left.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194608484a154a140a1a381a081a9416480))).map Grid.toRows)
private def box17503_14_gram2285_run0 : Option (Grid 11) := box17503_14_gram2285_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run0_eq : (box17503_14_gram2284_left.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194608484a154a140a1a381a081a9416480)) = box17503_14_gram2285_run0 := by decide +kernel

private def box17503_14_gram2285_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run0.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194))).map Grid.toRows)
private def box17503_14_gram2285_run8 : Option (Grid 11) := box17503_14_gram2285_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run8_eq : (box17503_14_gram2285_run0.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194)) = box17503_14_gram2285_run8 := by decide +kernel

private def box17503_14_gram2285_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run8.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a251))).map Grid.toRows)
private def box17503_14_gram2285_run16 : Option (Grid 11) := box17503_14_gram2285_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run16_eq : (box17503_14_gram2285_run8.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a251)) = box17503_14_gram2285_run16 := by decide +kernel

private def box17503_14_gram2285_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run16.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a4))).map Grid.toRows)
private def box17503_14_gram2285_run24 : Option (Grid 11) := box17503_14_gram2285_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run24_eq : (box17503_14_gram2285_run16.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a4)) = box17503_14_gram2285_run24 := by decide +kernel

private def box17503_14_gram2285_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run24.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a19381))).map Grid.toRows)
private def box17503_14_gram2285_run32 : Option (Grid 11) := box17503_14_gram2285_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run32_eq : (box17503_14_gram2285_run24.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a19381)) = box17503_14_gram2285_run32 := by decide +kernel

private def box17503_14_gram2285_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run32.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a5))).map Grid.toRows)
private def box17503_14_gram2285_run40 : Option (Grid 11) := box17503_14_gram2285_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run40_eq : (box17503_14_gram2285_run32.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a5)) = box17503_14_gram2285_run40 := by decide +kernel

private def box17503_14_gram2285_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run40.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296))).map Grid.toRows)
private def box17503_14_gram2285_run48 : Option (Grid 11) := box17503_14_gram2285_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run48_eq : (box17503_14_gram2285_run40.bind (run row17503Orientation.signs 8 0x312021a43254a2934293a253425332404296928532546480824095a84296)) = box17503_14_gram2285_run48 := by decide +kernel

private def box17503_14_gram2285_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2285_run48.bind (run row17503Orientation.signs 7 0x312021a43254a2934293a2534253))).map Grid.toRows)
private def box17503_14_gram2285_run56 : Option (Grid 11) := box17503_14_gram2285_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2285_run56_eq : (box17503_14_gram2285_run48.bind (run row17503Orientation.signs 7 0x312021a43254a2934293a2534253)) = box17503_14_gram2285_run56 := by decide +kernel

private theorem box17503_14_gram2285_run : box17503_14_gram2284_left.bind (run row17503Orientation.signs 63 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194608484a154a140a1a381a081a9416480) = box17503_14_gram2285_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194608484a154a140a1a381a081a9416480 box17503_14_gram2285_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194 box17503_14_gram2285_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a251 box17503_14_gram2285_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a4 box17503_14_gram2285_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a19381 box17503_14_gram2285_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a5 box17503_14_gram2285_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a43254a2934293a253425332404296928532546480824095a84296 box17503_14_gram2285_run48_eq (box17503_14_gram2285_run56_eq)))))))

def box17503_14_gram2285 : Tree 11 := .close 63 0x312021a43254a2934293a253425332404296928532546480824095a84296a94392439381867142516480429682a591a451a461946084a943924354a1938186714251648021503210429691a451a46194a943605254a192a143818671a2516480215053a851a850a891a451a46194608484a154a140a1a381a081a9416480
private theorem box17503_14_gram2285_checked : box17503_14_gram2285.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2284_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2285_run (by decide +kernel)

private def box17503_14_gram2286_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2284_right.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031))).map Grid.toRows)
private def box17503_14_gram2286_run0 : Option (Grid 11) := box17503_14_gram2286_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2286_run0_eq : (box17503_14_gram2284_right.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031)) = box17503_14_gram2286_run0 := by decide +kernel

private def box17503_14_gram2286_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2286_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a4))).map Grid.toRows)
private def box17503_14_gram2286_run8 : Option (Grid 11) := box17503_14_gram2286_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2286_run8_eq : (box17503_14_gram2286_run0.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a4)) = box17503_14_gram2286_run8 := by decide +kernel

private def box17503_14_gram2286_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2286_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480))).map Grid.toRows)
private def box17503_14_gram2286_run16 : Option (Grid 11) := box17503_14_gram2286_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2286_run16_eq : (box17503_14_gram2286_run8.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480)) = box17503_14_gram2286_run16 := by decide +kernel

private def box17503_14_gram2286_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2286_run16.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a1))).map Grid.toRows)
private def box17503_14_gram2286_run24 : Option (Grid 11) := box17503_14_gram2286_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2286_run24_eq : (box17503_14_gram2286_run16.bind (run row17503Orientation.signs 8 0x321021a432544293a2534253924354a1)) = box17503_14_gram2286_run24 := by decide +kernel

private theorem box17503_14_gram2286_run : box17503_14_gram2284_right.bind (run row17503Orientation.signs 32 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031) = box17503_14_gram2286_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031 box17503_14_gram2286_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a4 box17503_14_gram2286_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a432544293a2534253924354a13240429692a193814381a25142516480 box17503_14_gram2286_run16_eq (box17503_14_gram2286_run24_eq)))

def box17503_14_gram2286 : Tree 11 := .close 32 0x321021a432544293a2534253924354a13240429692a193814381a25142516480215053a891a851a850a886a791a451a487a184a154a140a1a381a081a941a031
private theorem box17503_14_gram2286_checked : box17503_14_gram2286.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2284_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2286_run (by decide +kernel)

def box17503_14_gram2284 : Tree 11 := .split 20 0x867161946480867161946480867161946480867161946480605251a850a8718384a18491a0818031 1 10 (157516641170946) box17503_14_gram2285 box17503_14_gram2286
private theorem box17503_14_gram2284_checked : box17503_14_gram2284.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2283_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2284_run box17503_14_gram2284_left_eq box17503_14_gram2284_right_eq box17503_14_gram2285_checked box17503_14_gram2286_checked

private def box17503_14_gram2287_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2283_right.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a891a487a184a140a1a981a381a0818031))).map Grid.toRows)
private def box17503_14_gram2287_run0 : Option (Grid 11) := box17503_14_gram2287_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run0_eq : (box17503_14_gram2283_right.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a891a487a184a140a1a981a381a0818031)) = box17503_14_gram2287_run0 := by decide +kernel

private def box17503_14_gram2287_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2287_run0.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a8))).map Grid.toRows)
private def box17503_14_gram2287_run8 : Option (Grid 11) := box17503_14_gram2287_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run8_eq : (box17503_14_gram2287_run0.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a8)) = box17503_14_gram2287_run8 := by decide +kernel

private def box17503_14_gram2287_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2287_run8.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a18491))).map Grid.toRows)
private def box17503_14_gram2287_run16 : Option (Grid 11) := box17503_14_gram2287_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run16_eq : (box17503_14_gram2287_run8.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a18491)) = box17503_14_gram2287_run16 := by decide +kernel

private def box17503_14_gram2287_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2287_run16.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8))).map Grid.toRows)
private def box17503_14_gram2287_run24 : Option (Grid 11) := box17503_14_gram2287_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run24_eq : (box17503_14_gram2287_run16.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8)) = box17503_14_gram2287_run24 := by decide +kernel

private def box17503_14_gram2287_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2287_run24.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a384919381))).map Grid.toRows)
private def box17503_14_gram2287_run32 : Option (Grid 11) := box17503_14_gram2287_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run32_eq : (box17503_14_gram2287_run24.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a384919381)) = box17503_14_gram2287_run32 := by decide +kernel

private def box17503_14_gram2287_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2287_run32.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296))).map Grid.toRows)
private def box17503_14_gram2287_run40 : Option (Grid 11) := box17503_14_gram2287_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run40_eq : (box17503_14_gram2287_run32.bind (run row17503Orientation.signs 8 0x6094409360926082906260525042908192717261435121808240213065984296)) = box17503_14_gram2287_run40 := by decide +kernel

private def box17503_14_gram2287_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2287_run40.bind (run row17503Orientation.signs 8 0x60944093609260829062605250429081))).map Grid.toRows)
private def box17503_14_gram2287_run48 : Option (Grid 11) := box17503_14_gram2287_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2287_run48_eq : (box17503_14_gram2287_run40.bind (run row17503Orientation.signs 8 0x60944093609260829062605250429081)) = box17503_14_gram2287_run48 := by decide +kernel

private theorem box17503_14_gram2287_run : box17503_14_gram2283_right.bind (run row17503Orientation.signs 56 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a891a487a184a140a1a981a381a0818031) = box17503_14_gram2287_run48 :=
  run_from_eq row17503Orientation.signs 8 48 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a891a487a184a140a1a981a381a0818031 box17503_14_gram2287_run0_eq (run_from_eq row17503Orientation.signs 8 40 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a8 box17503_14_gram2287_run8_eq (run_from_eq row17503Orientation.signs 8 32 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a18491 box17503_14_gram2287_run16_eq (run_from_eq row17503Orientation.signs 8 24 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8 box17503_14_gram2287_run24_eq (run_from_eq row17503Orientation.signs 8 16 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a384919381 box17503_14_gram2287_run32_eq (run_from_eq row17503Orientation.signs 8 8 0x6094409360926082906260525042908192717261435121808240213065984296 box17503_14_gram2287_run40_eq (box17503_14_gram2287_run48_eq))))))

def box17503_14_gram2287 : Tree 11 := .close 56 0x6094409360926082906260525042908192717261435121808240213065984296829532956194608454a392a3849193814351a251425164802150321097a895a8519886a7a69791a451a4605254a184919781a941215053a891a861a851a850a891a487a184a140a1a981a381a0818031
private theorem box17503_14_gram2287_checked : box17503_14_gram2287.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2283_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2287_run (by decide +kernel)

def box17503_14_gram2283 : Tree 11 := .split 4 0x903191a861a886a7 1 8 (164730420639040) box17503_14_gram2284 box17503_14_gram2287
private theorem box17503_14_gram2283_checked : box17503_14_gram2283.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2279_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2283_run box17503_14_gram2283_left_eq box17503_14_gram2283_right_eq box17503_14_gram2284_checked box17503_14_gram2287_checked

def box17503_14_gram2279 : Tree 11 := .split 4 0x95a3938140a1a031 8 10 (-89710961707705) box17503_14_gram2280 box17503_14_gram2283
private theorem box17503_14_gram2279_checked : box17503_14_gram2279.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2278_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2279_run box17503_14_gram2279_left_eq box17503_14_gram2279_right_eq box17503_14_gram2280_checked box17503_14_gram2283_checked

private def box17503_14_gram2288_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2278_right.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a487a175a184a154a140a1a081a941a031))).map Grid.toRows)
private def box17503_14_gram2288_run0 : Option (Grid 11) := box17503_14_gram2288_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run0_eq : (box17503_14_gram2278_right.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a487a175a184a154a140a1a081a941a031)) = box17503_14_gram2288_run0 := by decide +kernel

private def box17503_14_gram2288_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run0.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a4))).map Grid.toRows)
private def box17503_14_gram2288_run8 : Option (Grid 11) := box17503_14_gram2288_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run8_eq : (box17503_14_gram2288_run0.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a4)) = box17503_14_gram2288_run8 := by decide +kernel

private def box17503_14_gram2288_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run8.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a1))).map Grid.toRows)
private def box17503_14_gram2288_run16 : Option (Grid 11) := box17503_14_gram2288_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run16_eq : (box17503_14_gram2288_run8.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a1)) = box17503_14_gram2288_run16 := by decide +kernel

private def box17503_14_gram2288_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run16.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8))).map Grid.toRows)
private def box17503_14_gram2288_run24 : Option (Grid 11) := box17503_14_gram2288_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run24_eq : (box17503_14_gram2288_run16.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8)) = box17503_14_gram2288_run24 := by decide +kernel

private def box17503_14_gram2288_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run24.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351))).map Grid.toRows)
private def box17503_14_gram2288_run32 : Option (Grid 11) := box17503_14_gram2288_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run32_eq : (box17503_14_gram2288_run24.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351)) = box17503_14_gram2288_run32 := by decide +kernel

private def box17503_14_gram2288_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run32.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7))).map Grid.toRows)
private def box17503_14_gram2288_run40 : Option (Grid 11) := box17503_14_gram2288_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run40_eq : (box17503_14_gram2288_run32.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7)) = box17503_14_gram2288_run40 := by decide +kernel

private def box17503_14_gram2288_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run40.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240))).map Grid.toRows)
private def box17503_14_gram2288_run48 : Option (Grid 11) := box17503_14_gram2288_run48Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run48_eq : (box17503_14_gram2288_run40.bind (run row17503Orientation.signs 8 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240)) = box17503_14_gram2288_run48 := by decide +kernel

private def box17503_14_gram2288_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2288_run48.bind (run row17503Orientation.signs 7 0x321032a821a882a5a28521a482a3))).map Grid.toRows)
private def box17503_14_gram2288_run56 : Option (Grid 11) := box17503_14_gram2288_run56Rows.map Grid.ofRows
private theorem box17503_14_gram2288_run56_eq : (box17503_14_gram2288_run48.bind (run row17503Orientation.signs 7 0x321032a821a882a5a28521a482a3)) = box17503_14_gram2288_run56 := by decide +kernel

private theorem box17503_14_gram2288_run : box17503_14_gram2278_right.bind (run row17503Orientation.signs 63 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a487a175a184a154a140a1a081a941a031) = box17503_14_gram2288_run56 :=
  run_from_eq row17503Orientation.signs 8 55 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a487a175a184a154a140a1a081a941a031 box17503_14_gram2288_run0_eq (run_from_eq row17503Orientation.signs 8 47 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a4 box17503_14_gram2288_run8_eq (run_from_eq row17503Orientation.signs 8 39 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a1 box17503_14_gram2288_run16_eq (run_from_eq row17503Orientation.signs 8 31 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8 box17503_14_gram2288_run24_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351 box17503_14_gram2288_run32_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7 box17503_14_gram2288_run40_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240 box17503_14_gram2288_run48_eq (box17503_14_gram2288_run56_eq)))))))

def box17503_14_gram2288 : Tree 11 := .close 63 0x321032a821a882a5a28521a482a3a2934293a25342539243435142513240213042969243425164803240321086a7a6974296608454a18491938192714351a25172514251a9416480215097a853a8519886a7a69791a451a495a3605297a154a18491a941a31091a850a891a451a487a175a184a154a140a1a081a941a031
private theorem box17503_14_gram2288_checked : box17503_14_gram2288.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2278_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2288_run (by decide +kernel)

def box17503_14_gram2278 : Tree 11 := .split 6 0x503153a8a3717183a0818031 1 10 (163680793849423) box17503_14_gram2279 box17503_14_gram2288
private theorem box17503_14_gram2278_checked : box17503_14_gram2278.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2277_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2278_run box17503_14_gram2278_left_eq box17503_14_gram2278_right_eq box17503_14_gram2279_checked box17503_14_gram2288_checked

private def box17503_14_gram2289_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2277_right.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a891a861a851a8a19891a4a981a381a081))).map Grid.toRows)
private def box17503_14_gram2289_run0 : Option (Grid 11) := box17503_14_gram2289_run0Rows.map Grid.ofRows
private theorem box17503_14_gram2289_run0_eq : (box17503_14_gram2277_right.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a891a861a851a8a19891a4a981a381a081)) = box17503_14_gram2289_run0 := by decide +kernel

private def box17503_14_gram2289_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2289_run0.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a8))).map Grid.toRows)
private def box17503_14_gram2289_run8 : Option (Grid 11) := box17503_14_gram2289_run8Rows.map Grid.ofRows
private theorem box17503_14_gram2289_run8_eq : (box17503_14_gram2289_run0.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a8)) = box17503_14_gram2289_run8 := by decide +kernel

private def box17503_14_gram2289_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2289_run8.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a14391))).map Grid.toRows)
private def box17503_14_gram2289_run16 : Option (Grid 11) := box17503_14_gram2289_run16Rows.map Grid.ofRows
private theorem box17503_14_gram2289_run16_eq : (box17503_14_gram2289_run8.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a14391)) = box17503_14_gram2289_run16 := by decide +kernel

private def box17503_14_gram2289_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2289_run16.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a851984296))).map Grid.toRows)
private def box17503_14_gram2289_run24 : Option (Grid 11) := box17503_14_gram2289_run24Rows.map Grid.ofRows
private theorem box17503_14_gram2289_run24_eq : (box17503_14_gram2289_run16.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a851984296)) = box17503_14_gram2289_run24 := by decide +kernel

private def box17503_14_gram2289_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2289_run24.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130))).map Grid.toRows)
private def box17503_14_gram2289_run32 : Option (Grid 11) := box17503_14_gram2289_run32Rows.map Grid.ofRows
private theorem box17503_14_gram2289_run32_eq : (box17503_14_gram2289_run24.bind (run row17503Orientation.signs 8 0x32103254215454a34293938192717261435172512130)) = box17503_14_gram2289_run32 := by decide +kernel

private def box17503_14_gram2289_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram2289_run32.bind (run row17503Orientation.signs 3 0x321032542154))).map Grid.toRows)
private def box17503_14_gram2289_run40 : Option (Grid 11) := box17503_14_gram2289_run40Rows.map Grid.ofRows
private theorem box17503_14_gram2289_run40_eq : (box17503_14_gram2289_run32.bind (run row17503Orientation.signs 3 0x321032542154)) = box17503_14_gram2289_run40 := by decide +kernel

private theorem box17503_14_gram2289_run : box17503_14_gram2277_right.bind (run row17503Orientation.signs 43 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a891a861a851a8a19891a4a981a381a081) = box17503_14_gram2289_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a891a861a851a8a19891a4a981a381a081 box17503_14_gram2289_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a8 box17503_14_gram2289_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a14391 box17503_14_gram2289_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a851984296 box17503_14_gram2289_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x32103254215454a34293938192717261435172512130 box17503_14_gram2289_run32_eq (box17503_14_gram2289_run40_eq)))))

def box17503_14_gram2289 : Tree 11 := .close 43 0x32103254215454a34293938192717261435172512130321032a981a971a975a853a85198429691a451a4619454a392a397a187a143919381a251a94121a0a310a21064a953a891a861a851a8a19891a4a981a381a081
private theorem box17503_14_gram2289_checked : box17503_14_gram2289.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2277_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram2289_run (by decide +kernel)

def box17503_14_gram2277 : Tree 11 := .split 9 0x91a451a454a1a941519891a4a94191a887a1 1 8 (176708850399454) box17503_14_gram2278 box17503_14_gram2289
theorem box17503_14_gram2277_checked : box17503_14_gram2277.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram2276_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram2277_run box17503_14_gram2277_left_eq box17503_14_gram2277_right_eq box17503_14_gram2278_checked box17503_14_gram2289_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
