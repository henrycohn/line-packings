module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box11.Bounds

/-! # Gram checks for row 17503 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_11_gram1980_run : box17503_11_gram1979_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1979_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1979_left

private def box17503_11_gram1980_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1979_left 0 0 8 10 (-12231384150710) false).map Grid.toRows)
private def box17503_11_gram1980_left : Option (Grid 11) := box17503_11_gram1980_leftRows.map Grid.ofRows
private theorem box17503_11_gram1980_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1979_left 0 0 8 10 (-12231384150710) false = box17503_11_gram1980_left := by decide +kernel

private def box17503_11_gram1980_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1979_left 0 0 8 10 (-12231384150710) true).map Grid.toRows)
private def box17503_11_gram1980_right : Option (Grid 11) := box17503_11_gram1980_rightRows.map Grid.ofRows
private theorem box17503_11_gram1980_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1979_left 0 0 8 10 (-12231384150710) true = box17503_11_gram1980_right := by decide +kernel

private def box17503_11_gram1981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1980_left.bind (run row17503Orientation.signs 2 0x95a8a285))).map Grid.toRows)
private def box17503_11_gram1981_run0 : Option (Grid 11) := box17503_11_gram1981_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1981_run0_eq : (box17503_11_gram1980_left.bind (run row17503Orientation.signs 2 0x95a8a285)) = box17503_11_gram1981_run0 := by decide +kernel

private theorem box17503_11_gram1981_run : box17503_11_gram1980_left.bind (run row17503Orientation.signs 2 0x95a8a285) = box17503_11_gram1981_run0 :=
  box17503_11_gram1981_run0_eq

private def box17503_11_gram1981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1981_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1981_left : Option (Grid 11) := box17503_11_gram1981_leftRows.map Grid.ofRows
private theorem box17503_11_gram1981_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1981_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1981_left := by decide +kernel

private def box17503_11_gram1981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1981_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1981_right : Option (Grid 11) := box17503_11_gram1981_rightRows.map Grid.ofRows
private theorem box17503_11_gram1981_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1981_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1981_right := by decide +kernel

private def box17503_11_gram1982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1981_left.bind (run row17503Orientation.signs 7 0x51a454a1904151a851a4918484a1))).map Grid.toRows)
private def box17503_11_gram1982_run0 : Option (Grid 11) := box17503_11_gram1982_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1982_run0_eq : (box17503_11_gram1981_left.bind (run row17503Orientation.signs 7 0x51a454a1904151a851a4918484a1)) = box17503_11_gram1982_run0 := by decide +kernel

private theorem box17503_11_gram1982_run : box17503_11_gram1981_left.bind (run row17503Orientation.signs 7 0x51a454a1904151a851a4918484a1) = box17503_11_gram1982_run0 :=
  box17503_11_gram1982_run0_eq

private def box17503_11_gram1982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1982_run0 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1982_left : Option (Grid 11) := box17503_11_gram1982_leftRows.map Grid.ofRows
private theorem box17503_11_gram1982_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1982_run0 0 0 1 8 (163049309957412) false = box17503_11_gram1982_left := by decide +kernel

private def box17503_11_gram1982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1982_run0 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1982_right : Option (Grid 11) := box17503_11_gram1982_rightRows.map Grid.ofRows
private theorem box17503_11_gram1982_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1982_run0 0 0 1 8 (163049309957412) true = box17503_11_gram1982_right := by decide +kernel

private def box17503_11_gram1983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1982_left.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a94151a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_11_gram1983_run0 : Option (Grid 11) := box17503_11_gram1983_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1983_run0_eq : (box17503_11_gram1982_left.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a94151a89184918384a1a3819381a0818031)) = box17503_11_gram1983_run0 := by decide +kernel

private def box17503_11_gram1983_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1983_run0.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a941))).map Grid.toRows)
private def box17503_11_gram1983_run8 : Option (Grid 11) := box17503_11_gram1983_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1983_run8_eq : (box17503_11_gram1983_run0.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a941)) = box17503_11_gram1983_run8 := by decide +kernel

private def box17503_11_gram1983_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1983_run8.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1983_run16 : Option (Grid 11) := box17503_11_gram1983_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1983_run16_eq : (box17503_11_gram1983_run8.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a285)) = box17503_11_gram1983_run16 := by decide +kernel

private def box17503_11_gram1983_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1983_run16.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a0))).map Grid.toRows)
private def box17503_11_gram1983_run24 : Option (Grid 11) := box17503_11_gram1983_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1983_run24_eq : (box17503_11_gram1983_run16.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a0)) = box17503_11_gram1983_run24 := by decide +kernel

private def box17503_11_gram1983_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1983_run24.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a285))).map Grid.toRows)
private def box17503_11_gram1983_run32 : Option (Grid 11) := box17503_11_gram1983_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1983_run32_eq : (box17503_11_gram1983_run24.bind (run row17503Orientation.signs 8 0x934242a12130321021a44293324092a8429882a042a0a285)) = box17503_11_gram1983_run32 := by decide +kernel

private def box17503_11_gram1983_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1983_run32.bind (run row17503Orientation.signs 4 0x934242a121303210))).map Grid.toRows)
private def box17503_11_gram1983_run40 : Option (Grid 11) := box17503_11_gram1983_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1983_run40_eq : (box17503_11_gram1983_run32.bind (run row17503Orientation.signs 4 0x934242a121303210)) = box17503_11_gram1983_run40 := by decide +kernel

private theorem box17503_11_gram1983_run : box17503_11_gram1982_left.bind (run row17503Orientation.signs 44 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a94151a89184918384a1a3819381a0818031) = box17503_11_gram1983_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a94151a89184918384a1a3819381a0818031 box17503_11_gram1983_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a941 box17503_11_gram1983_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a285 box17503_11_gram1983_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a0 box17503_11_gram1983_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x934242a12130321021a44293324092a8429882a042a0a285 box17503_11_gram1983_run32_eq (box17503_11_gram1983_run40_eq)))))

def box17503_11_gram1983 : Tree 11 := .close 44 0x934242a12130321021a44293324092a8429882a042a0a28582a0a28582a0a28582a0a285923182a032a0213032a8a28582a0a28582a0a28582a093a8a943938143814081a251a94151a89184918384a1a3819381a0818031
private theorem box17503_11_gram1983_checked : box17503_11_gram1983.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1982_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1983_run (by decide +kernel)

private def box17503_11_gram1984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1982_right.bind (run row17503Orientation.signs 6 0x51a891839381438150818031))).map Grid.toRows)
private def box17503_11_gram1984_run0 : Option (Grid 11) := box17503_11_gram1984_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1984_run0_eq : (box17503_11_gram1982_right.bind (run row17503Orientation.signs 6 0x51a891839381438150818031)) = box17503_11_gram1984_run0 := by decide +kernel

private theorem box17503_11_gram1984_run : box17503_11_gram1982_right.bind (run row17503Orientation.signs 6 0x51a891839381438150818031) = box17503_11_gram1984_run0 :=
  box17503_11_gram1984_run0_eq

private def box17503_11_gram1984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1984_run0 0 0 1 10 (155709010922258) false).map Grid.toRows)
private def box17503_11_gram1984_left : Option (Grid 11) := box17503_11_gram1984_leftRows.map Grid.ofRows
private theorem box17503_11_gram1984_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1984_run0 0 0 1 10 (155709010922258) false = box17503_11_gram1984_left := by decide +kernel

private def box17503_11_gram1984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1984_run0 0 0 1 10 (155709010922258) true).map Grid.toRows)
private def box17503_11_gram1984_right : Option (Grid 11) := box17503_11_gram1984_rightRows.map Grid.ofRows
private theorem box17503_11_gram1984_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1984_run0 0 0 1 10 (155709010922258) true = box17503_11_gram1984_right := by decide +kernel

private def box17503_11_gram1985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1984_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a14381425153a851a884a154a1a381a081))).map Grid.toRows)
private def box17503_11_gram1985_run0 : Option (Grid 11) := box17503_11_gram1985_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1985_run0_eq : (box17503_11_gram1984_left.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a14381425153a851a884a154a1a381a081)) = box17503_11_gram1985_run0 := by decide +kernel

private def box17503_11_gram1985_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1985_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a1))).map Grid.toRows)
private def box17503_11_gram1985_run8 : Option (Grid 11) := box17503_11_gram1985_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1985_run8_eq : (box17503_11_gram1985_run0.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a1)) = box17503_11_gram1985_run8 := by decide +kernel

private def box17503_11_gram1985_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1985_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a941))).map Grid.toRows)
private def box17503_11_gram1985_run16 : Option (Grid 11) := box17503_11_gram1985_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1985_run16_eq : (box17503_11_gram1985_run8.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a941)) = box17503_11_gram1985_run16 := by decide +kernel

private def box17503_11_gram1985_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1985_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a285))).map Grid.toRows)
private def box17503_11_gram1985_run24 : Option (Grid 11) := box17503_11_gram1985_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1985_run24_eq : (box17503_11_gram1985_run16.bind (run row17503Orientation.signs 8 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a285)) = box17503_11_gram1985_run24 := by decide +kernel

private def box17503_11_gram1985_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1985_run24.bind (run row17503Orientation.signs 7 0xa285918382a093a8a285a94182a0))).map Grid.toRows)
private def box17503_11_gram1985_run32 : Option (Grid 11) := box17503_11_gram1985_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1985_run32_eq : (box17503_11_gram1985_run24.bind (run row17503Orientation.signs 7 0xa285918382a093a8a285a94182a0)) = box17503_11_gram1985_run32 := by decide +kernel

private theorem box17503_11_gram1985_run : box17503_11_gram1984_left.bind (run row17503Orientation.signs 39 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a14381425153a851a884a154a1a381a081) = box17503_11_gram1985_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a14381425153a851a884a154a1a381a081 box17503_11_gram1985_run0_eq (run_from_eq row17503Orientation.signs 8 23 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a1 box17503_11_gram1985_run8_eq (run_from_eq row17503Orientation.signs 8 15 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a941 box17503_11_gram1985_run16_eq (run_from_eq row17503Orientation.signs 8 7 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a285 box17503_11_gram1985_run24_eq (box17503_11_gram1985_run32_eq))))

private def box17503_11_gram1985_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1985_run32 0 0 8 10 (-18469541836430) false).map Grid.toRows)
private def box17503_11_gram1985_left : Option (Grid 11) := box17503_11_gram1985_leftRows.map Grid.ofRows
private theorem box17503_11_gram1985_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1985_run32 0 0 8 10 (-18469541836430) false = box17503_11_gram1985_left := by decide +kernel

private def box17503_11_gram1985_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1985_run32 0 0 8 10 (-18469541836430) true).map Grid.toRows)
private def box17503_11_gram1985_right : Option (Grid 11) := box17503_11_gram1985_rightRows.map Grid.ofRows
private theorem box17503_11_gram1985_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1985_run32 0 0 8 10 (-18469541836430) true = box17503_11_gram1985_right := by decide +kernel

private def box17503_11_gram1986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1985_left.bind (run row17503Orientation.signs 8 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1986_run0 : Option (Grid 11) := box17503_11_gram1986_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1986_run0_eq : (box17503_11_gram1985_left.bind (run row17503Orientation.signs 8 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0)) = box17503_11_gram1986_run0 := by decide +kernel

private def box17503_11_gram1986_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1986_run0.bind (run row17503Orientation.signs 5 0xa0414098905295a892a8))).map Grid.toRows)
private def box17503_11_gram1986_run8 : Option (Grid 11) := box17503_11_gram1986_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1986_run8_eq : (box17503_11_gram1986_run0.bind (run row17503Orientation.signs 5 0xa0414098905295a892a8)) = box17503_11_gram1986_run8 := by decide +kernel

private theorem box17503_11_gram1986_run : box17503_11_gram1985_left.bind (run row17503Orientation.signs 13 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0) = box17503_11_gram1986_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0 box17503_11_gram1986_run0_eq (box17503_11_gram1986_run8_eq)

def box17503_11_gram1986 : Tree 11 := .close 13 0xa0414098905295a892a850a8a2859285a94384a1a381a08182a0
private theorem box17503_11_gram1986_checked : box17503_11_gram1986.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1985_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1986_run (by decide +kernel)

private def box17503_11_gram1987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1985_right.bind (run row17503Orientation.signs 8 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398a28592859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_11_gram1987_run0 : Option (Grid 11) := box17503_11_gram1987_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1987_run0_eq : (box17503_11_gram1985_right.bind (run row17503Orientation.signs 8 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398a28592859184a94384a1a381a08182a0)) = box17503_11_gram1987_run0 := by decide +kernel

private def box17503_11_gram1987_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1987_run0.bind (run row17503Orientation.signs 8 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398))).map Grid.toRows)
private def box17503_11_gram1987_run8 : Option (Grid 11) := box17503_11_gram1987_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1987_run8_eq : (box17503_11_gram1987_run0.bind (run row17503Orientation.signs 8 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398)) = box17503_11_gram1987_run8 := by decide +kernel

private def box17503_11_gram1987_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1987_run8.bind (run row17503Orientation.signs 8 0x409880949052405195419580918090a8928551a49543905254a1))).map Grid.toRows)
private def box17503_11_gram1987_run16 : Option (Grid 11) := box17503_11_gram1987_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1987_run16_eq : (box17503_11_gram1987_run8.bind (run row17503Orientation.signs 8 0x409880949052405195419580918090a8928551a49543905254a1)) = box17503_11_gram1987_run16 := by decide +kernel

private def box17503_11_gram1987_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1987_run16.bind (run row17503Orientation.signs 5 0x40988094905240519541))).map Grid.toRows)
private def box17503_11_gram1987_run24 : Option (Grid 11) := box17503_11_gram1987_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1987_run24_eq : (box17503_11_gram1987_run16.bind (run row17503Orientation.signs 5 0x40988094905240519541)) = box17503_11_gram1987_run24 := by decide +kernel

private theorem box17503_11_gram1987_run : box17503_11_gram1985_right.bind (run row17503Orientation.signs 29 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398a28592859184a94384a1a381a08182a0) = box17503_11_gram1987_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398a28592859184a94384a1a381a08182a0 box17503_11_gram1987_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398 box17503_11_gram1987_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x409880949052405195419580918090a8928551a49543905254a1 box17503_11_gram1987_run16_eq (box17503_11_gram1987_run24_eq)))

def box17503_11_gram1987 : Tree 11 := .close 29 0x409880949052405195419580918090a8928551a49543905254a1a94182a095a853a892a851a850a84398a28592859184a94384a1a381a08182a0
private theorem box17503_11_gram1987_checked : box17503_11_gram1987.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1985_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1987_run (by decide +kernel)

def box17503_11_gram1985 : Tree 11 := .split 39 0xa285918382a093a8a285a94182a0a28582a0a285918382a0a28582a0a28582a0a285954354a182a093a8a285a94182a0a28582a0a251213051a4325454a14381425153a851a884a154a1a381a081 8 10 (-18469541836430) box17503_11_gram1986 box17503_11_gram1987
private theorem box17503_11_gram1985_checked : box17503_11_gram1985.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1984_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1985_run box17503_11_gram1985_left_eq box17503_11_gram1985_right_eq box17503_11_gram1986_checked box17503_11_gram1987_checked

private def box17503_11_gram1988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1984_right.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a850a851a4a94384a154a1a381a081a941))).map Grid.toRows)
private def box17503_11_gram1988_run0 : Option (Grid 11) := box17503_11_gram1988_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run0_eq : (box17503_11_gram1984_right.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a850a851a4a94384a154a1a381a081a941)) = box17503_11_gram1988_run0 := by decide +kernel

private def box17503_11_gram1988_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run0.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a8))).map Grid.toRows)
private def box17503_11_gram1988_run8 : Option (Grid 11) := box17503_11_gram1988_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run8_eq : (box17503_11_gram1988_run0.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a8)) = box17503_11_gram1988_run8 := by decide +kernel

private def box17503_11_gram1988_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run8.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0))).map Grid.toRows)
private def box17503_11_gram1988_run16 : Option (Grid 11) := box17503_11_gram1988_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run16_eq : (box17503_11_gram1988_run8.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0)) = box17503_11_gram1988_run16 := by decide +kernel

private def box17503_11_gram1988_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run16.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a49543))).map Grid.toRows)
private def box17503_11_gram1988_run24 : Option (Grid 11) := box17503_11_gram1988_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run24_eq : (box17503_11_gram1988_run16.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a49543)) = box17503_11_gram1988_run24 := by decide +kernel

private def box17503_11_gram1988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run24.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a2859285))).map Grid.toRows)
private def box17503_11_gram1988_run32 : Option (Grid 11) := box17503_11_gram1988_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run32_eq : (box17503_11_gram1988_run24.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a2859285)) = box17503_11_gram1988_run32 := by decide +kernel

private def box17503_11_gram1988_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run32.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a980))).map Grid.toRows)
private def box17503_11_gram1988_run40 : Option (Grid 11) := box17503_11_gram1988_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run40_eq : (box17503_11_gram1988_run32.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a980)) = box17503_11_gram1988_run40 := by decide +kernel

private def box17503_11_gram1988_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run40.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a941))).map Grid.toRows)
private def box17503_11_gram1988_run48 : Option (Grid 11) := box17503_11_gram1988_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run48_eq : (box17503_11_gram1988_run40.bind (run row17503Orientation.signs 8 0x905295a19251a941954190319580918090a891a450929052a941)) = box17503_11_gram1988_run48 := by decide +kernel

private def box17503_11_gram1988_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1988_run48.bind (run row17503Orientation.signs 5 0x905295a19251a9419541))).map Grid.toRows)
private def box17503_11_gram1988_run56 : Option (Grid 11) := box17503_11_gram1988_run56Rows.map Grid.ofRows
private theorem box17503_11_gram1988_run56_eq : (box17503_11_gram1988_run48.bind (run row17503Orientation.signs 5 0x905295a19251a9419541)) = box17503_11_gram1988_run56 := by decide +kernel

private theorem box17503_11_gram1988_run : box17503_11_gram1984_right.bind (run row17503Orientation.signs 61 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a850a851a4a94384a154a1a381a081a941) = box17503_11_gram1988_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a850a851a4a94384a154a1a381a081a941 box17503_11_gram1988_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a8 box17503_11_gram1988_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0 box17503_11_gram1988_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a49543 box17503_11_gram1988_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a2859285 box17503_11_gram1988_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a980 box17503_11_gram1988_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x905295a19251a941954190319580918090a891a450929052a941 box17503_11_gram1988_run48_eq (box17503_11_gram1988_run56_eq)))))))

def box17503_11_gram1988 : Tree 11 := .close 61 0x905295a19251a941954190319580918090a891a450929052a9419031a98095a8928591a4905282a0a98095a8a2859285905282a0a980a28592859543905254a182a0a285928551a4954354a182a0a28551a454a182a0a28582a0a28582a091834381a25193a853a851a850a851a4a94384a154a1a381a081a941
private theorem box17503_11_gram1988_checked : box17503_11_gram1988.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1984_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1988_run (by decide +kernel)

def box17503_11_gram1984 : Tree 11 := .split 6 0x51a891839381438150818031 1 10 (155709010922258) box17503_11_gram1985 box17503_11_gram1988
private theorem box17503_11_gram1984_checked : box17503_11_gram1984.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1982_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1984_run box17503_11_gram1984_left_eq box17503_11_gram1984_right_eq box17503_11_gram1985_checked box17503_11_gram1988_checked

def box17503_11_gram1982 : Tree 11 := .split 7 0x51a454a1904151a851a4918484a1 1 8 (163049309957412) box17503_11_gram1983 box17503_11_gram1984
private theorem box17503_11_gram1982_checked : box17503_11_gram1982.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1981_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1982_run box17503_11_gram1982_left_eq box17503_11_gram1982_right_eq box17503_11_gram1983_checked box17503_11_gram1984_checked

private def box17503_11_gram1989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1981_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a1904151a851a4918484a1a041))).map Grid.toRows)
private def box17503_11_gram1989_run0 : Option (Grid 11) := box17503_11_gram1989_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1989_run0_eq : (box17503_11_gram1981_right.bind (run row17503Orientation.signs 8 0xa25151a454a151a454a1904151a851a4918484a1a041)) = box17503_11_gram1989_run0 := by decide +kernel

private def box17503_11_gram1989_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1989_run0.bind (run row17503Orientation.signs 3 0xa25151a454a1))).map Grid.toRows)
private def box17503_11_gram1989_run8 : Option (Grid 11) := box17503_11_gram1989_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1989_run8_eq : (box17503_11_gram1989_run0.bind (run row17503Orientation.signs 3 0xa25151a454a1)) = box17503_11_gram1989_run8 := by decide +kernel

private theorem box17503_11_gram1989_run : box17503_11_gram1981_right.bind (run row17503Orientation.signs 11 0xa25151a454a151a454a1904151a851a4918484a1a041) = box17503_11_gram1989_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa25151a454a151a454a1904151a851a4918484a1a041 box17503_11_gram1989_run0_eq (box17503_11_gram1989_run8_eq)

private def box17503_11_gram1989_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1989_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1989_left : Option (Grid 11) := box17503_11_gram1989_leftRows.map Grid.ofRows
private theorem box17503_11_gram1989_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1989_run8 0 0 1 8 (163049309957412) false = box17503_11_gram1989_left := by decide +kernel

private def box17503_11_gram1989_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1989_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1989_right : Option (Grid 11) := box17503_11_gram1989_rightRows.map Grid.ofRows
private theorem box17503_11_gram1989_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1989_run8 0 0 1 8 (163049309957412) true = box17503_11_gram1989_right := by decide +kernel

private def box17503_11_gram1990_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1989_left.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184918384a1a38193814381a08150818031))).map Grid.toRows)
private def box17503_11_gram1990_run0 : Option (Grid 11) := box17503_11_gram1990_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run0_eq : (box17503_11_gram1989_left.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184918384a1a38193814381a08150818031)) = box17503_11_gram1990_run0 := by decide +kernel

private def box17503_11_gram1990_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1990_run0.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1990_run8 : Option (Grid 11) := box17503_11_gram1990_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run8_eq : (box17503_11_gram1990_run0.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184)) = box17503_11_gram1990_run8 := by decide +kernel

private def box17503_11_gram1990_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1990_run8.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a0))).map Grid.toRows)
private def box17503_11_gram1990_run16 : Option (Grid 11) := box17503_11_gram1990_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run16_eq : (box17503_11_gram1990_run8.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a0)) = box17503_11_gram1990_run16 := by decide +kernel

private def box17503_11_gram1990_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1990_run16.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a0))).map Grid.toRows)
private def box17503_11_gram1990_run24 : Option (Grid 11) := box17503_11_gram1990_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run24_eq : (box17503_11_gram1990_run16.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a0)) = box17503_11_gram1990_run24 := by decide +kernel

private def box17503_11_gram1990_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1990_run24.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a0))).map Grid.toRows)
private def box17503_11_gram1990_run32 : Option (Grid 11) := box17503_11_gram1990_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run32_eq : (box17503_11_gram1990_run24.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a0)) = box17503_11_gram1990_run32 := by decide +kernel

private def box17503_11_gram1990_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1990_run32.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a45092))).map Grid.toRows)
private def box17503_11_gram1990_run40 : Option (Grid 11) := box17503_11_gram1990_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run40_eq : (box17503_11_gram1990_run32.bind (run row17503Orientation.signs 8 0x905295a1a9419031a98095809180913091a45092)) = box17503_11_gram1990_run40 := by decide +kernel

private def box17503_11_gram1990_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1990_run40.bind (run row17503Orientation.signs 2 0x905295a1))).map Grid.toRows)
private def box17503_11_gram1990_run48 : Option (Grid 11) := box17503_11_gram1990_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1990_run48_eq : (box17503_11_gram1990_run40.bind (run row17503Orientation.signs 2 0x905295a1)) = box17503_11_gram1990_run48 := by decide +kernel

private theorem box17503_11_gram1990_run : box17503_11_gram1989_left.bind (run row17503Orientation.signs 50 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184918384a1a38193814381a08150818031) = box17503_11_gram1990_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184918384a1a38193814381a08150818031 box17503_11_gram1990_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184 box17503_11_gram1990_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a0 box17503_11_gram1990_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a0 box17503_11_gram1990_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a0 box17503_11_gram1990_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x905295a1a9419031a98095809180913091a45092 box17503_11_gram1990_run40_eq (box17503_11_gram1990_run48_eq))))))

def box17503_11_gram1990 : Tree 11 := .close 50 0x905295a1a9419031a98095809180913091a450929052a980958092a8a2855092905282a092a8a285954354a182a0a285928582a093a890a8a28551a4a943954354a182a093a8a285a94182a053a851a850a89184918384a1a38193814381a08150818031
private theorem box17503_11_gram1990_checked : box17503_11_gram1990.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1989_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1990_run (by decide +kernel)

private def box17503_11_gram1991_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1989_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a14381a94151a8918393818031))).map Grid.toRows)
private def box17503_11_gram1991_run0 : Option (Grid 11) := box17503_11_gram1991_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1991_run0_eq : (box17503_11_gram1989_right.bind (run row17503Orientation.signs 8 0x51a454a151a454a14381a94151a8918393818031)) = box17503_11_gram1991_run0 := by decide +kernel

private def box17503_11_gram1991_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1991_run0.bind (run row17503Orientation.signs 2 0x51a454a1))).map Grid.toRows)
private def box17503_11_gram1991_run8 : Option (Grid 11) := box17503_11_gram1991_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1991_run8_eq : (box17503_11_gram1991_run0.bind (run row17503Orientation.signs 2 0x51a454a1)) = box17503_11_gram1991_run8 := by decide +kernel

private theorem box17503_11_gram1991_run : box17503_11_gram1989_right.bind (run row17503Orientation.signs 10 0x51a454a151a454a14381a94151a8918393818031) = box17503_11_gram1991_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x51a454a151a454a14381a94151a8918393818031 box17503_11_gram1991_run0_eq (box17503_11_gram1991_run8_eq)

private def box17503_11_gram1991_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1991_run8 0 0 1 10 (168185326293697) false).map Grid.toRows)
private def box17503_11_gram1991_left : Option (Grid 11) := box17503_11_gram1991_leftRows.map Grid.ofRows
private theorem box17503_11_gram1991_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1991_run8 0 0 1 10 (168185326293697) false = box17503_11_gram1991_left := by decide +kernel

private def box17503_11_gram1991_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1991_run8 0 0 1 10 (168185326293697) true).map Grid.toRows)
private def box17503_11_gram1991_right : Option (Grid 11) := box17503_11_gram1991_rightRows.map Grid.ofRows
private theorem box17503_11_gram1991_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1991_run8 0 0 1 10 (168185326293697) true = box17503_11_gram1991_right := by decide +kernel

private def box17503_11_gram1992_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1991_left.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4918484a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1992_run0 : Option (Grid 11) := box17503_11_gram1992_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1992_run0_eq : (box17503_11_gram1991_left.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4918484a154a140a1a381a081a251)) = box17503_11_gram1992_run0 := by decide +kernel

private def box17503_11_gram1992_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1992_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a8))).map Grid.toRows)
private def box17503_11_gram1992_run8 : Option (Grid 11) := box17503_11_gram1992_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1992_run8_eq : (box17503_11_gram1992_run0.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a8)) = box17503_11_gram1992_run8 := by decide +kernel

private def box17503_11_gram1992_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1992_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943))).map Grid.toRows)
private def box17503_11_gram1992_run16 : Option (Grid 11) := box17503_11_gram1992_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1992_run16_eq : (box17503_11_gram1992_run8.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943)) = box17503_11_gram1992_run16 := by decide +kernel

private def box17503_11_gram1992_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1992_run16.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849091809130))).map Grid.toRows)
private def box17503_11_gram1992_run24 : Option (Grid 11) := box17503_11_gram1992_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1992_run24_eq : (box17503_11_gram1992_run16.bind (run row17503Orientation.signs 8 0x9043905250a140a143819541a041849091809130)) = box17503_11_gram1992_run24 := by decide +kernel

private def box17503_11_gram1992_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1992_run24.bind (run row17503Orientation.signs 2 0x90439052))).map Grid.toRows)
private def box17503_11_gram1992_run32 : Option (Grid 11) := box17503_11_gram1992_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1992_run32_eq : (box17503_11_gram1992_run24.bind (run row17503Orientation.signs 2 0x90439052)) = box17503_11_gram1992_run32 := by decide +kernel

private theorem box17503_11_gram1992_run : box17503_11_gram1991_left.bind (run row17503Orientation.signs 34 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4918484a154a140a1a381a081a251) = box17503_11_gram1992_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4918484a154a140a1a381a081a251 box17503_11_gram1992_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a8 box17503_11_gram1992_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943 box17503_11_gram1992_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9043905250a140a143819541a041849091809130 box17503_11_gram1992_run24_eq (box17503_11_gram1992_run32_eq))))

def box17503_11_gram1992 : Tree 11 := .close 34 0x9043905250a140a143819541a04184909180913040989052508193a890a8928551a4a943954354a1438182a093a853a851a850a851a4918484a154a140a1a381a081a251
private theorem box17503_11_gram1992_checked : box17503_11_gram1992.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1991_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1992_run (by decide +kernel)

private def box17503_11_gram1993_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1991_right.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a851a4a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1993_run0 : Option (Grid 11) := box17503_11_gram1993_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1993_run0_eq : (box17503_11_gram1991_right.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a851a4a94384a154a140a1a381a081a251)) = box17503_11_gram1993_run0 := by decide +kernel

private def box17503_11_gram1993_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1993_run0.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a8))).map Grid.toRows)
private def box17503_11_gram1993_run8 : Option (Grid 11) := box17503_11_gram1993_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1993_run8_eq : (box17503_11_gram1993_run0.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a8)) = box17503_11_gram1993_run8 := by decide +kernel

private def box17503_11_gram1993_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1993_run8.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943))).map Grid.toRows)
private def box17503_11_gram1993_run16 : Option (Grid 11) := box17503_11_gram1993_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1993_run16_eq : (box17503_11_gram1993_run8.bind (run row17503Orientation.signs 8 0x4098809440939052508193a890a8928551a4a943)) = box17503_11_gram1993_run16 := by decide +kernel

private def box17503_11_gram1993_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1993_run16.bind (run row17503Orientation.signs 2 0x40988094))).map Grid.toRows)
private def box17503_11_gram1993_run24 : Option (Grid 11) := box17503_11_gram1993_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1993_run24_eq : (box17503_11_gram1993_run16.bind (run row17503Orientation.signs 2 0x40988094)) = box17503_11_gram1993_run24 := by decide +kernel

private theorem box17503_11_gram1993_run : box17503_11_gram1991_right.bind (run row17503Orientation.signs 26 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a851a4a94384a154a140a1a381a081a251) = box17503_11_gram1993_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a851a4a94384a154a140a1a381a081a251 box17503_11_gram1993_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a8 box17503_11_gram1993_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x4098809440939052508193a890a8928551a4a943 box17503_11_gram1993_run16_eq (box17503_11_gram1993_run24_eq)))

def box17503_11_gram1993 : Tree 11 := .close 26 0x4098809440939052508193a890a8928551a4a943954354a15381438182a093a851a850a851a4a94384a154a140a1a381a081a251
private theorem box17503_11_gram1993_checked : box17503_11_gram1993.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1991_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1993_run (by decide +kernel)

def box17503_11_gram1991 : Tree 11 := .split 10 0x51a454a151a454a14381a94151a8918393818031 1 10 (168185326293697) box17503_11_gram1992 box17503_11_gram1993
private theorem box17503_11_gram1991_checked : box17503_11_gram1991.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1989_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1991_run box17503_11_gram1991_left_eq box17503_11_gram1991_right_eq box17503_11_gram1992_checked box17503_11_gram1993_checked

def box17503_11_gram1989 : Tree 11 := .split 11 0xa25151a454a151a454a1904151a851a4918484a1a041 1 8 (163049309957412) box17503_11_gram1990 box17503_11_gram1991
private theorem box17503_11_gram1989_checked : box17503_11_gram1989.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1981_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1989_run box17503_11_gram1989_left_eq box17503_11_gram1989_right_eq box17503_11_gram1990_checked box17503_11_gram1991_checked

def box17503_11_gram1981 : Tree 11 := .split 2 0x95a8a285 1 10 (161947168607978) box17503_11_gram1982 box17503_11_gram1989
private theorem box17503_11_gram1981_checked : box17503_11_gram1981.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1980_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1981_run box17503_11_gram1981_left_eq box17503_11_gram1981_right_eq box17503_11_gram1982_checked box17503_11_gram1989_checked

private def box17503_11_gram1994_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1980_right.bind (run row17503Orientation.signs 8 0x9381903195a853a8a285918484a19381))).map Grid.toRows)
private def box17503_11_gram1994_run0 : Option (Grid 11) := box17503_11_gram1994_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1994_run0_eq : (box17503_11_gram1980_right.bind (run row17503Orientation.signs 8 0x9381903195a853a8a285918484a19381)) = box17503_11_gram1994_run0 := by decide +kernel

private theorem box17503_11_gram1994_run : box17503_11_gram1980_right.bind (run row17503Orientation.signs 8 0x9381903195a853a8a285918484a19381) = box17503_11_gram1994_run0 :=
  box17503_11_gram1994_run0_eq

private def box17503_11_gram1994_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1994_run0 0 0 1 10 (161947168607978) false).map Grid.toRows)
private def box17503_11_gram1994_left : Option (Grid 11) := box17503_11_gram1994_leftRows.map Grid.ofRows
private theorem box17503_11_gram1994_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1994_run0 0 0 1 10 (161947168607978) false = box17503_11_gram1994_left := by decide +kernel

private def box17503_11_gram1994_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1994_run0 0 0 1 10 (161947168607978) true).map Grid.toRows)
private def box17503_11_gram1994_right : Option (Grid 11) := box17503_11_gram1994_rightRows.map Grid.ofRows
private theorem box17503_11_gram1994_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1994_run0 0 0 1 10 (161947168607978) true = box17503_11_gram1994_right := by decide +kernel

private def box17503_11_gram1995_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1994_left.bind (run row17503Orientation.signs 8 0x93a854a1a94151a4918354a1938153a851a851a4918484a1a381))).map Grid.toRows)
private def box17503_11_gram1995_run0 : Option (Grid 11) := box17503_11_gram1995_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1995_run0_eq : (box17503_11_gram1994_left.bind (run row17503Orientation.signs 8 0x93a854a1a94151a4918354a1938153a851a851a4918484a1a381)) = box17503_11_gram1995_run0 := by decide +kernel

private def box17503_11_gram1995_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1995_run0.bind (run row17503Orientation.signs 5 0x93a854a1a94151a49183))).map Grid.toRows)
private def box17503_11_gram1995_run8 : Option (Grid 11) := box17503_11_gram1995_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1995_run8_eq : (box17503_11_gram1995_run0.bind (run row17503Orientation.signs 5 0x93a854a1a94151a49183)) = box17503_11_gram1995_run8 := by decide +kernel

private theorem box17503_11_gram1995_run : box17503_11_gram1994_left.bind (run row17503Orientation.signs 13 0x93a854a1a94151a4918354a1938153a851a851a4918484a1a381) = box17503_11_gram1995_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x93a854a1a94151a4918354a1938153a851a851a4918484a1a381 box17503_11_gram1995_run0_eq (box17503_11_gram1995_run8_eq)

private def box17503_11_gram1995_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1995_run8 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1995_left : Option (Grid 11) := box17503_11_gram1995_leftRows.map Grid.ofRows
private theorem box17503_11_gram1995_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1995_run8 0 0 1 8 (163049309957412) false = box17503_11_gram1995_left := by decide +kernel

private def box17503_11_gram1995_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1995_run8 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1995_right : Option (Grid 11) := box17503_11_gram1995_rightRows.map Grid.ofRows
private theorem box17503_11_gram1995_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1995_run8 0 0 1 8 (163049309957412) true = box17503_11_gram1995_right := by decide +kernel

private def box17503_11_gram1996_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1995_left.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3a94340a1a3814381a081a25142518031))).map Grid.toRows)
private def box17503_11_gram1996_run0 : Option (Grid 11) := box17503_11_gram1996_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1996_run0_eq : (box17503_11_gram1995_left.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3a94340a1a3814381a081a25142518031)) = box17503_11_gram1996_run0 := by decide +kernel

private def box17503_11_gram1996_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1996_run0.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3))).map Grid.toRows)
private def box17503_11_gram1996_run8 : Option (Grid 11) := box17503_11_gram1996_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1996_run8_eq : (box17503_11_gram1996_run0.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3)) = box17503_11_gram1996_run8 := by decide +kernel

private def box17503_11_gram1996_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1996_run8.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a0))).map Grid.toRows)
private def box17503_11_gram1996_run16 : Option (Grid 11) := box17503_11_gram1996_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1996_run16_eq : (box17503_11_gram1996_run8.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a0)) = box17503_11_gram1996_run16 := by decide +kernel

private def box17503_11_gram1996_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1996_run16.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130))).map Grid.toRows)
private def box17503_11_gram1996_run24 : Option (Grid 11) := box17503_11_gram1996_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1996_run24_eq : (box17503_11_gram1996_run16.bind (run row17503Orientation.signs 8 0x8094906260329231213032106394219332a064502130)) = box17503_11_gram1996_run24 := by decide +kernel

private def box17503_11_gram1996_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1996_run24.bind (run row17503Orientation.signs 3 0x809490626032))).map Grid.toRows)
private def box17503_11_gram1996_run32 : Option (Grid 11) := box17503_11_gram1996_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1996_run32_eq : (box17503_11_gram1996_run24.bind (run row17503Orientation.signs 3 0x809490626032)) = box17503_11_gram1996_run32 := by decide +kernel

private theorem box17503_11_gram1996_run : box17503_11_gram1995_left.bind (run row17503Orientation.signs 35 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3a94340a1a3814381a081a25142518031) = box17503_11_gram1996_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3a94340a1a3814381a081a25142518031 box17503_11_gram1996_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3 box17503_11_gram1996_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a0 box17503_11_gram1996_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x8094906260329231213032106394219332a064502130 box17503_11_gram1996_run24_eq (box17503_11_gram1996_run32_eq))))

def box17503_11_gram1996 : Tree 11 := .close 35 0x8094906260329231213032106394219332a06450213032859184918343816571a251405184a082a0213075a893a853a850a8325487a3a94340a1a3814381a081a25142518031
private theorem box17503_11_gram1996_checked : box17503_11_gram1996.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1995_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1996_run (by decide +kernel)

private def box17503_11_gram1997_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1995_right.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3a94384a1a3814381a081508142518031))).map Grid.toRows)
private def box17503_11_gram1997_run0 : Option (Grid 11) := box17503_11_gram1997_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1997_run0_eq : (box17503_11_gram1995_right.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3a94384a1a3814381a081508142518031)) = box17503_11_gram1997_run0 := by decide +kernel

private def box17503_11_gram1997_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1997_run0.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3))).map Grid.toRows)
private def box17503_11_gram1997_run8 : Option (Grid 11) := box17503_11_gram1997_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1997_run8_eq : (box17503_11_gram1997_run0.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3)) = box17503_11_gram1997_run8 := by decide +kernel

private def box17503_11_gram1997_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1997_run8.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a8))).map Grid.toRows)
private def box17503_11_gram1997_run16 : Option (Grid 11) := box17503_11_gram1997_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1997_run16_eq : (box17503_11_gram1997_run8.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a8)) = box17503_11_gram1997_run16 := by decide +kernel

private def box17503_11_gram1997_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1997_run16.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a4))).map Grid.toRows)
private def box17503_11_gram1997_run24 : Option (Grid 11) := box17503_11_gram1997_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1997_run24_eq : (box17503_11_gram1997_run16.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a4)) = box17503_11_gram1997_run24 := by decide +kernel

private def box17503_11_gram1997_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1997_run24.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a842969251))).map Grid.toRows)
private def box17503_11_gram1997_run32 : Option (Grid 11) := box17503_11_gram1997_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1997_run32_eq : (box17503_11_gram1997_run24.bind (run row17503Orientation.signs 8 0xa251a24121303210215442939243324093a842969251)) = box17503_11_gram1997_run32 := by decide +kernel

private def box17503_11_gram1997_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1997_run32.bind (run row17503Orientation.signs 3 0xa251a2412130))).map Grid.toRows)
private def box17503_11_gram1997_run40 : Option (Grid 11) := box17503_11_gram1997_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1997_run40_eq : (box17503_11_gram1997_run32.bind (run row17503Orientation.signs 3 0xa251a2412130)) = box17503_11_gram1997_run40 := by decide +kernel

private theorem box17503_11_gram1997_run : box17503_11_gram1995_right.bind (run row17503Orientation.signs 43 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3a94384a1a3814381a081508142518031) = box17503_11_gram1997_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3a94384a1a3814381a081508142518031 box17503_11_gram1997_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3 box17503_11_gram1997_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a8 box17503_11_gram1997_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a4 box17503_11_gram1997_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa251a24121303210215442939243324093a842969251 box17503_11_gram1997_run32_eq (box17503_11_gram1997_run40_eq)))))

def box17503_11_gram1997 : Tree 11 := .close 43 0xa251a24121303210215442939243324093a84296925142514051a941954192316450213051a43254918354a1657142514051213075a893a853a851a850a843989184325487a3a94384a1a3814381a081508142518031
private theorem box17503_11_gram1997_checked : box17503_11_gram1997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1995_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1997_run (by decide +kernel)

def box17503_11_gram1995 : Tree 11 := .split 13 0x93a854a1a94151a4918354a1938153a851a851a4918484a1a381 1 8 (163049309957412) box17503_11_gram1996 box17503_11_gram1997
private theorem box17503_11_gram1995_checked : box17503_11_gram1995.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1994_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1995_run box17503_11_gram1995_left_eq box17503_11_gram1995_right_eq box17503_11_gram1996_checked box17503_11_gram1997_checked

private def box17503_11_gram1998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1994_right.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425193a851a454a1a94151a4918354a1438151a851a4918484a1a371a041))).map Grid.toRows)
private def box17503_11_gram1998_run0 : Option (Grid 11) := box17503_11_gram1998_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1998_run0_eq : (box17503_11_gram1994_right.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425193a851a454a1a94151a4918354a1438151a851a4918484a1a371a041)) = box17503_11_gram1998_run0 := by decide +kernel

private def box17503_11_gram1998_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1998_run0.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425193a851a454a1a94151a49183))).map Grid.toRows)
private def box17503_11_gram1998_run8 : Option (Grid 11) := box17503_11_gram1998_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1998_run8_eq : (box17503_11_gram1998_run0.bind (run row17503Orientation.signs 8 0x93a8a94151a43254918354a1425193a851a454a1a94151a49183)) = box17503_11_gram1998_run8 := by decide +kernel

private def box17503_11_gram1998_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1998_run8.bind (run row17503Orientation.signs 5 0x93a8a94151a432549183))).map Grid.toRows)
private def box17503_11_gram1998_run16 : Option (Grid 11) := box17503_11_gram1998_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1998_run16_eq : (box17503_11_gram1998_run8.bind (run row17503Orientation.signs 5 0x93a8a94151a432549183)) = box17503_11_gram1998_run16 := by decide +kernel

private theorem box17503_11_gram1998_run : box17503_11_gram1994_right.bind (run row17503Orientation.signs 21 0x93a8a94151a43254918354a1425193a851a454a1a94151a4918354a1438151a851a4918484a1a371a041) = box17503_11_gram1998_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93a8a94151a43254918354a1425193a851a454a1a94151a4918354a1438151a851a4918484a1a371a041 box17503_11_gram1998_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93a8a94151a43254918354a1425193a851a454a1a94151a49183 box17503_11_gram1998_run8_eq (box17503_11_gram1998_run16_eq))

private def box17503_11_gram1998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1998_run16 0 0 1 8 (163049309957412) false).map Grid.toRows)
private def box17503_11_gram1998_left : Option (Grid 11) := box17503_11_gram1998_leftRows.map Grid.ofRows
private theorem box17503_11_gram1998_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1998_run16 0 0 1 8 (163049309957412) false = box17503_11_gram1998_left := by decide +kernel

private def box17503_11_gram1998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1998_run16 0 0 1 8 (163049309957412) true).map Grid.toRows)
private def box17503_11_gram1998_right : Option (Grid 11) := box17503_11_gram1998_rightRows.map Grid.ofRows
private theorem box17503_11_gram1998_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1998_run16 0 0 1 8 (163049309957412) true = box17503_11_gram1998_right := by decide +kernel

private def box17503_11_gram1999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1998_left.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a94384a1a3814381a081a251425180312130))).map Grid.toRows)
private def box17503_11_gram1999_run0 : Option (Grid 11) := box17503_11_gram1999_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1999_run0_eq : (box17503_11_gram1998_left.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a94384a1a3814381a081a251425180312130)) = box17503_11_gram1999_run0 := by decide +kernel

private def box17503_11_gram1999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1999_run0.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a943))).map Grid.toRows)
private def box17503_11_gram1999_run8 : Option (Grid 11) := box17503_11_gram1999_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1999_run8_eq : (box17503_11_gram1999_run0.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a943)) = box17503_11_gram1999_run8 := by decide +kernel

private def box17503_11_gram1999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1999_run8.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a8))).map Grid.toRows)
private def box17503_11_gram1999_run16 : Option (Grid 11) := box17503_11_gram1999_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1999_run16_eq : (box17503_11_gram1999_run8.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a8)) = box17503_11_gram1999_run16 := by decide +kernel

private def box17503_11_gram1999_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1999_run16.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a2932193213032102193))).map Grid.toRows)
private def box17503_11_gram1999_run24 : Option (Grid 11) := box17503_11_gram1999_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1999_run24_eq : (box17503_11_gram1999_run16.bind (run row17503Orientation.signs 8 0x809440934392906260324251405192312130321042a5a2932193213032102193)) = box17503_11_gram1999_run24 := by decide +kernel

private def box17503_11_gram1999_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1999_run24.bind (run row17503Orientation.signs 8 0x80944093439290626032425140519231))).map Grid.toRows)
private def box17503_11_gram1999_run32 : Option (Grid 11) := box17503_11_gram1999_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1999_run32_eq : (box17503_11_gram1999_run24.bind (run row17503Orientation.signs 8 0x80944093439290626032425140519231)) = box17503_11_gram1999_run32 := by decide +kernel

private theorem box17503_11_gram1999_run : box17503_11_gram1998_left.bind (run row17503Orientation.signs 40 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a94384a1a3814381a081a251425180312130) = box17503_11_gram1999_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a94384a1a3814381a081a251425180312130 box17503_11_gram1999_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a943 box17503_11_gram1999_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a8 box17503_11_gram1999_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x809440934392906260324251405192312130321042a5a2932193213032102193 box17503_11_gram1999_run24_eq (box17503_11_gram1999_run32_eq))))

def box17503_11_gram1999 : Tree 11 := .close 40 0x809440934392906260324251405192312130321042a5a293219321303210219354a132a021303285a25182a0213093a853a851a890a850a8918432549183a94384a1a3814381a081a251425180312130
private theorem box17503_11_gram1999_checked : box17503_11_gram1999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1998_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1999_run (by decide +kernel)

private def box17503_11_gram2000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1998_right.bind (run row17503Orientation.signs 8 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_11_gram2000_run0 : Option (Grid 11) := box17503_11_gram2000_run0Rows.map Grid.ofRows
private theorem box17503_11_gram2000_run0_eq : (box17503_11_gram1998_right.bind (run row17503Orientation.signs 8 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031)) = box17503_11_gram2000_run0 := by decide +kernel

private def box17503_11_gram2000_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2000_run0.bind (run row17503Orientation.signs 8 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a8))).map Grid.toRows)
private def box17503_11_gram2000_run8 : Option (Grid 11) := box17503_11_gram2000_run8Rows.map Grid.ofRows
private theorem box17503_11_gram2000_run8_eq : (box17503_11_gram2000_run0.bind (run row17503Orientation.signs 8 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a8)) = box17503_11_gram2000_run8 := by decide +kernel

private def box17503_11_gram2000_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2000_run8.bind (run row17503Orientation.signs 8 0xa140a0984098905250814051954192a882a551a4))).map Grid.toRows)
private def box17503_11_gram2000_run16 : Option (Grid 11) := box17503_11_gram2000_run16Rows.map Grid.ofRows
private theorem box17503_11_gram2000_run16_eq : (box17503_11_gram2000_run8.bind (run row17503Orientation.signs 8 0xa140a0984098905250814051954192a882a551a4)) = box17503_11_gram2000_run16 := by decide +kernel

private def box17503_11_gram2000_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram2000_run16.bind (run row17503Orientation.signs 2 0xa140a098))).map Grid.toRows)
private def box17503_11_gram2000_run24 : Option (Grid 11) := box17503_11_gram2000_run24Rows.map Grid.ofRows
private theorem box17503_11_gram2000_run24_eq : (box17503_11_gram2000_run16.bind (run row17503Orientation.signs 2 0xa140a098)) = box17503_11_gram2000_run24 := by decide +kernel

private theorem box17503_11_gram2000_run : box17503_11_gram1998_right.bind (run row17503Orientation.signs 26 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031) = box17503_11_gram2000_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031 box17503_11_gram2000_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a8 box17503_11_gram2000_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa140a0984098905250814051954192a882a551a4 box17503_11_gram2000_run16_eq (box17503_11_gram2000_run24_eq)))

def box17503_11_gram2000 : Tree 11 := .close 26 0xa140a0984098905250814051954192a882a551a4918354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031
private theorem box17503_11_gram2000_checked : box17503_11_gram2000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1998_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram2000_run (by decide +kernel)

def box17503_11_gram1998 : Tree 11 := .split 21 0x93a8a94151a43254918354a1425193a851a454a1a94151a4918354a1438151a851a4918484a1a371a041 1 8 (163049309957412) box17503_11_gram1999 box17503_11_gram2000
private theorem box17503_11_gram1998_checked : box17503_11_gram1998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1994_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1998_run box17503_11_gram1998_left_eq box17503_11_gram1998_right_eq box17503_11_gram1999_checked box17503_11_gram2000_checked

def box17503_11_gram1994 : Tree 11 := .split 8 0x9381903195a853a8a285918484a19381 1 10 (161947168607978) box17503_11_gram1995 box17503_11_gram1998
private theorem box17503_11_gram1994_checked : box17503_11_gram1994.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1980_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1994_run box17503_11_gram1994_left_eq box17503_11_gram1994_right_eq box17503_11_gram1995_checked box17503_11_gram1998_checked

def box17503_11_gram1980 : Tree 11 := .split 0 0x0 8 10 (-12231384150710) box17503_11_gram1981 box17503_11_gram1994
theorem box17503_11_gram1980_checked : box17503_11_gram1980.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1979_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1980_run box17503_11_gram1980_left_eq box17503_11_gram1980_right_eq box17503_11_gram1981_checked box17503_11_gram1994_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
