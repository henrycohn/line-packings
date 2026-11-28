module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram2116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2115_left.bind (run row17503Orientation.signs 1 0x4381))).map Grid.toRows)
private def box17503_12_gram2116_run0 : Option (Grid 11) := box17503_12_gram2116_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2116_run0_eq : (box17503_12_gram2115_left.bind (run row17503Orientation.signs 1 0x4381)) = box17503_12_gram2116_run0 := by decide +kernel

private theorem box17503_12_gram2116_run : box17503_12_gram2115_left.bind (run row17503Orientation.signs 1 0x4381) = box17503_12_gram2116_run0 :=
  box17503_12_gram2116_run0_eq

private def box17503_12_gram2116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2116_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram2116_left : Option (Grid 11) := box17503_12_gram2116_leftRows.map Grid.ofRows
private theorem box17503_12_gram2116_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2116_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram2116_left := by decide +kernel

private def box17503_12_gram2116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2116_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram2116_right : Option (Grid 11) := box17503_12_gram2116_rightRows.map Grid.ofRows
private theorem box17503_12_gram2116_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2116_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram2116_right := by decide +kernel

private def box17503_12_gram2117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2116_left.bind (run row17503Orientation.signs 2 0x95a8a285))).map Grid.toRows)
private def box17503_12_gram2117_run0 : Option (Grid 11) := box17503_12_gram2117_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2117_run0_eq : (box17503_12_gram2116_left.bind (run row17503Orientation.signs 2 0x95a8a285)) = box17503_12_gram2117_run0 := by decide +kernel

private theorem box17503_12_gram2117_run : box17503_12_gram2116_left.bind (run row17503Orientation.signs 2 0x95a8a285) = box17503_12_gram2117_run0 :=
  box17503_12_gram2117_run0_eq

private def box17503_12_gram2117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2117_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2117_left : Option (Grid 11) := box17503_12_gram2117_leftRows.map Grid.ofRows
private theorem box17503_12_gram2117_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2117_run0 0 0 1 10 (162524551325042) false = box17503_12_gram2117_left := by decide +kernel

private def box17503_12_gram2117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2117_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2117_right : Option (Grid 11) := box17503_12_gram2117_rightRows.map Grid.ofRows
private theorem box17503_12_gram2117_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2117_run0 0 0 1 10 (162524551325042) true = box17503_12_gram2117_right := by decide +kernel

private def box17503_12_gram2118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2117_left.bind (run row17503Orientation.signs 1 0x51a4))).map Grid.toRows)
private def box17503_12_gram2118_run0 : Option (Grid 11) := box17503_12_gram2118_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2118_run0_eq : (box17503_12_gram2117_left.bind (run row17503Orientation.signs 1 0x51a4)) = box17503_12_gram2118_run0 := by decide +kernel

private theorem box17503_12_gram2118_run : box17503_12_gram2117_left.bind (run row17503Orientation.signs 1 0x51a4) = box17503_12_gram2118_run0 :=
  box17503_12_gram2118_run0_eq

private def box17503_12_gram2118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2118_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2118_left : Option (Grid 11) := box17503_12_gram2118_leftRows.map Grid.ofRows
private theorem box17503_12_gram2118_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2118_run0 0 0 1 8 (163608991697155) false = box17503_12_gram2118_left := by decide +kernel

private def box17503_12_gram2118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2118_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2118_right : Option (Grid 11) := box17503_12_gram2118_rightRows.map Grid.ofRows
private theorem box17503_12_gram2118_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2118_run0 0 0 1 8 (163608991697155) true = box17503_12_gram2118_right := by decide +kernel

private def box17503_12_gram2119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2118_left.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a94151a89184918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram2119_run0 : Option (Grid 11) := box17503_12_gram2119_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2119_run0_eq : (box17503_12_gram2118_left.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a94151a89184918384a1a3819381a0818031)) = box17503_12_gram2119_run0 := by decide +kernel

private def box17503_12_gram2119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2119_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a941))).map Grid.toRows)
private def box17503_12_gram2119_run8 : Option (Grid 11) := box17503_12_gram2119_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2119_run8_eq : (box17503_12_gram2119_run0.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a941)) = box17503_12_gram2119_run8 := by decide +kernel

private def box17503_12_gram2119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2119_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2119_run16 : Option (Grid 11) := box17503_12_gram2119_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2119_run16_eq : (box17503_12_gram2119_run8.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0)) = box17503_12_gram2119_run16 := by decide +kernel

private def box17503_12_gram2119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2119_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_12_gram2119_run24 : Option (Grid 11) := box17503_12_gram2119_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2119_run24_eq : (box17503_12_gram2119_run16.bind (run row17503Orientation.signs 8 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0)) = box17503_12_gram2119_run24 := by decide +kernel

private def box17503_12_gram2119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2119_run24.bind (run row17503Orientation.signs 5 0xa28582a0a285923182a0))).map Grid.toRows)
private def box17503_12_gram2119_run32 : Option (Grid 11) := box17503_12_gram2119_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2119_run32_eq : (box17503_12_gram2119_run24.bind (run row17503Orientation.signs 5 0xa28582a0a285923182a0)) = box17503_12_gram2119_run32 := by decide +kernel

private theorem box17503_12_gram2119_run : box17503_12_gram2118_left.bind (run row17503Orientation.signs 37 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a94151a89184918384a1a3819381a0818031) = box17503_12_gram2119_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a94151a89184918384a1a3819381a0818031 box17503_12_gram2119_run0_eq (run_from_eq row17503Orientation.signs 8 21 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a941 box17503_12_gram2119_run8_eq (run_from_eq row17503Orientation.signs 8 13 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0 box17503_12_gram2119_run16_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0 box17503_12_gram2119_run24_eq (box17503_12_gram2119_run32_eq))))

private def box17503_12_gram2119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2119_run32 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram2119_left : Option (Grid 11) := box17503_12_gram2119_leftRows.map Grid.ofRows
private theorem box17503_12_gram2119_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2119_run32 0 0 8 10 (-19612408882595) false = box17503_12_gram2119_left := by decide +kernel

private def box17503_12_gram2119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2119_run32 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram2119_right : Option (Grid 11) := box17503_12_gram2119_rightRows.map Grid.ofRows
private theorem box17503_12_gram2119_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2119_run32 0 0 8 10 (-19612408882595) true = box17503_12_gram2119_right := by decide +kernel

private def box17503_12_gram2120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2119_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a832a84298a285954354a182a042a095a893a853a850a8a285a943a38182a0))).map Grid.toRows)
private def box17503_12_gram2120_run0 : Option (Grid 11) := box17503_12_gram2120_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2120_run0_eq : (box17503_12_gram2119_left.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a832a84298a285954354a182a042a095a893a853a850a8a285a943a38182a0)) = box17503_12_gram2120_run0 := by decide +kernel

private def box17503_12_gram2120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2120_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a832a84298a285954354a182a042a0))).map Grid.toRows)
private def box17503_12_gram2120_run8 : Option (Grid 11) := box17503_12_gram2120_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2120_run8_eq : (box17503_12_gram2120_run0.bind (run row17503Orientation.signs 8 0x4210409821a44293905292a832a84298a285954354a182a042a0)) = box17503_12_gram2120_run8 := by decide +kernel

private def box17503_12_gram2120_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2120_run8.bind (run row17503Orientation.signs 5 0x4210409821a442939052))).map Grid.toRows)
private def box17503_12_gram2120_run16 : Option (Grid 11) := box17503_12_gram2120_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2120_run16_eq : (box17503_12_gram2120_run8.bind (run row17503Orientation.signs 5 0x4210409821a442939052)) = box17503_12_gram2120_run16 := by decide +kernel

private theorem box17503_12_gram2120_run : box17503_12_gram2119_left.bind (run row17503Orientation.signs 21 0x4210409821a44293905292a832a84298a285954354a182a042a095a893a853a850a8a285a943a38182a0) = box17503_12_gram2120_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x4210409821a44293905292a832a84298a285954354a182a042a095a893a853a850a8a285a943a38182a0 box17503_12_gram2120_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x4210409821a44293905292a832a84298a285954354a182a042a0 box17503_12_gram2120_run8_eq (box17503_12_gram2120_run16_eq))

def box17503_12_gram2120 : Tree 11 := .close 21 0x4210409821a44293905292a832a84298a285954354a182a042a095a893a853a850a8a285a943a38182a0
private theorem box17503_12_gram2120_checked : box17503_12_gram2120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2119_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2120_run (by decide +kernel)

private def box17503_12_gram2121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2119_right.bind (run row17503Orientation.signs 8 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a850a8a2859184a94384a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram2121_run0 : Option (Grid 11) := box17503_12_gram2121_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2121_run0_eq : (box17503_12_gram2119_right.bind (run row17503Orientation.signs 8 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a850a8a2859184a94384a1a381a08182a0)) = box17503_12_gram2121_run0 := by decide +kernel

private def box17503_12_gram2121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2121_run0.bind (run row17503Orientation.signs 8 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a8))).map Grid.toRows)
private def box17503_12_gram2121_run8 : Option (Grid 11) := box17503_12_gram2121_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2121_run8_eq : (box17503_12_gram2121_run0.bind (run row17503Orientation.signs 8 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a8)) = box17503_12_gram2121_run8 := by decide +kernel

private def box17503_12_gram2121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2121_run8.bind (run row17503Orientation.signs 8 0xa541542121305120321021a44293321092a84298a2852193))).map Grid.toRows)
private def box17503_12_gram2121_run16 : Option (Grid 11) := box17503_12_gram2121_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2121_run16_eq : (box17503_12_gram2121_run8.bind (run row17503Orientation.signs 8 0xa541542121305120321021a44293321092a84298a2852193)) = box17503_12_gram2121_run16 := by decide +kernel

private def box17503_12_gram2121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2121_run16.bind (run row17503Orientation.signs 4 0xa541542121305120))).map Grid.toRows)
private def box17503_12_gram2121_run24 : Option (Grid 11) := box17503_12_gram2121_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2121_run24_eq : (box17503_12_gram2121_run16.bind (run row17503Orientation.signs 4 0xa541542121305120)) = box17503_12_gram2121_run24 := by decide +kernel

private theorem box17503_12_gram2121_run : box17503_12_gram2119_right.bind (run row17503Orientation.signs 28 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a850a8a2859184a94384a1a381a08182a0) = box17503_12_gram2121_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a850a8a2859184a94384a1a381a08182a0 box17503_12_gram2121_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a8 box17503_12_gram2121_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa541542121305120321021a44293321092a84298a2852193 box17503_12_gram2121_run16_eq (box17503_12_gram2121_run24_eq)))

def box17503_12_gram2121 : Tree 11 := .close 28 0xa541542121305120321021a44293321092a84298a285219354a182a042a032a0213093a832a851a850a8a2859184a94384a1a381a08182a0
private theorem box17503_12_gram2121_checked : box17503_12_gram2121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2119_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2121_run (by decide +kernel)

def box17503_12_gram2119 : Tree 11 := .split 37 0xa28582a0a285923182a0213032a8a28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a28582a093a8a28582a0938143814081a251a94151a89184918384a1a3819381a0818031 8 10 (-19612408882595) box17503_12_gram2120 box17503_12_gram2121
private theorem box17503_12_gram2119_checked : box17503_12_gram2119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2118_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2119_run box17503_12_gram2119_left_eq box17503_12_gram2119_right_eq box17503_12_gram2120_checked box17503_12_gram2121_checked

private def box17503_12_gram2122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2118_right.bind (run row17503Orientation.signs 8 0x93a843819081a9419184918384a1a381938150818031))).map Grid.toRows)
private def box17503_12_gram2122_run0 : Option (Grid 11) := box17503_12_gram2122_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2122_run0_eq : (box17503_12_gram2118_right.bind (run row17503Orientation.signs 8 0x93a843819081a9419184918384a1a381938150818031)) = box17503_12_gram2122_run0 := by decide +kernel

private def box17503_12_gram2122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2122_run0.bind (run row17503Orientation.signs 3 0x93a843819081))).map Grid.toRows)
private def box17503_12_gram2122_run8 : Option (Grid 11) := box17503_12_gram2122_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2122_run8_eq : (box17503_12_gram2122_run0.bind (run row17503Orientation.signs 3 0x93a843819081)) = box17503_12_gram2122_run8 := by decide +kernel

private theorem box17503_12_gram2122_run : box17503_12_gram2118_right.bind (run row17503Orientation.signs 11 0x93a843819081a9419184918384a1a381938150818031) = box17503_12_gram2122_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a843819081a9419184918384a1a381938150818031 box17503_12_gram2122_run0_eq (box17503_12_gram2122_run8_eq)

private def box17503_12_gram2122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2122_run8 0 0 8 10 (-19612408882595) false).map Grid.toRows)
private def box17503_12_gram2122_left : Option (Grid 11) := box17503_12_gram2122_leftRows.map Grid.ofRows
private theorem box17503_12_gram2122_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2122_run8 0 0 8 10 (-19612408882595) false = box17503_12_gram2122_left := by decide +kernel

private def box17503_12_gram2122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2122_run8 0 0 8 10 (-19612408882595) true).map Grid.toRows)
private def box17503_12_gram2122_right : Option (Grid 11) := box17503_12_gram2122_rightRows.map Grid.ofRows
private theorem box17503_12_gram2122_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2122_run8 0 0 8 10 (-19612408882595) true = box17503_12_gram2122_right := by decide +kernel

private def box17503_12_gram2123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2122_left.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a893a853a851a850a8a285a943a381a081))).map Grid.toRows)
private def box17503_12_gram2123_run0 : Option (Grid 11) := box17503_12_gram2123_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2123_run0_eq : (box17503_12_gram2122_left.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a893a853a851a850a8a285a943a381a081)) = box17503_12_gram2123_run0 := by decide +kernel

private def box17503_12_gram2123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2123_run0.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a8))).map Grid.toRows)
private def box17503_12_gram2123_run8 : Option (Grid 11) := box17503_12_gram2123_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2123_run8_eq : (box17503_12_gram2123_run0.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a8)) = box17503_12_gram2123_run8 := by decide +kernel

private def box17503_12_gram2123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2123_run8.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a4))).map Grid.toRows)
private def box17503_12_gram2123_run16 : Option (Grid 11) := box17503_12_gram2123_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2123_run16_eq : (box17503_12_gram2123_run8.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a4)) = box17503_12_gram2123_run16 := by decide +kernel

private def box17503_12_gram2123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2123_run16.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a0))).map Grid.toRows)
private def box17503_12_gram2123_run24 : Option (Grid 11) := box17503_12_gram2123_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2123_run24_eq : (box17503_12_gram2123_run16.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a0)) = box17503_12_gram2123_run24 := by decide +kernel

private def box17503_12_gram2123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2123_run24.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a285))).map Grid.toRows)
private def box17503_12_gram2123_run32 : Option (Grid 11) := box17503_12_gram2123_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2123_run32_eq : (box17503_12_gram2123_run24.bind (run row17503Orientation.signs 8 0x931091a490529031a98095a892a8a285)) = box17503_12_gram2123_run32 := by decide +kernel

private theorem box17503_12_gram2123_run : box17503_12_gram2122_left.bind (run row17503Orientation.signs 40 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a893a853a851a850a8a285a943a381a081) = box17503_12_gram2123_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a893a853a851a850a8a285a943a381a081 box17503_12_gram2123_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a8 box17503_12_gram2123_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a4 box17503_12_gram2123_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a0 box17503_12_gram2123_run24_eq (box17503_12_gram2123_run32_eq))))

def box17503_12_gram2123 : Tree 11 := .close 40 0x931091a490529031a98095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28551a454a182a0a28582a09183a251215095a893a853a851a850a8a285a943a381a081
private theorem box17503_12_gram2123_checked : box17503_12_gram2123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2122_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2123_run (by decide +kernel)

private def box17503_12_gram2124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2122_right.bind (run row17503Orientation.signs 8 0x21303254425151a454a195a853a851a8a285))).map Grid.toRows)
private def box17503_12_gram2124_run0 : Option (Grid 11) := box17503_12_gram2124_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2124_run0_eq : (box17503_12_gram2122_right.bind (run row17503Orientation.signs 8 0x21303254425151a454a195a853a851a8a285)) = box17503_12_gram2124_run0 := by decide +kernel

private def box17503_12_gram2124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2124_run0.bind (run row17503Orientation.signs 1 0x2130))).map Grid.toRows)
private def box17503_12_gram2124_run8 : Option (Grid 11) := box17503_12_gram2124_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2124_run8_eq : (box17503_12_gram2124_run0.bind (run row17503Orientation.signs 1 0x2130)) = box17503_12_gram2124_run8 := by decide +kernel

private theorem box17503_12_gram2124_run : box17503_12_gram2122_right.bind (run row17503Orientation.signs 9 0x21303254425151a454a195a853a851a8a285) = box17503_12_gram2124_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x21303254425151a454a195a853a851a8a285 box17503_12_gram2124_run0_eq (box17503_12_gram2124_run8_eq)

private def box17503_12_gram2124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2124_run8 0 0 1 10 (156310979914501) false).map Grid.toRows)
private def box17503_12_gram2124_left : Option (Grid 11) := box17503_12_gram2124_leftRows.map Grid.ofRows
private theorem box17503_12_gram2124_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2124_run8 0 0 1 10 (156310979914501) false = box17503_12_gram2124_left := by decide +kernel

private def box17503_12_gram2124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2124_run8 0 0 1 10 (156310979914501) true).map Grid.toRows)
private def box17503_12_gram2124_right : Option (Grid 11) := box17503_12_gram2124_rightRows.map Grid.ofRows
private theorem box17503_12_gram2124_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2124_run8 0 0 1 10 (156310979914501) true = box17503_12_gram2124_right := by decide +kernel

private def box17503_12_gram2125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2124_left.bind (run row17503Orientation.signs 8 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a870a850a887a3a94384a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2125_run0 : Option (Grid 11) := box17503_12_gram2125_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2125_run0_eq : (box17503_12_gram2124_left.bind (run row17503Orientation.signs 8 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a870a850a887a3a94384a1a381a081a251)) = box17503_12_gram2125_run0 := by decide +kernel

private def box17503_12_gram2125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2125_run0.bind (run row17503Orientation.signs 8 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a8))).map Grid.toRows)
private def box17503_12_gram2125_run8 : Option (Grid 11) := box17503_12_gram2125_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2125_run8_eq : (box17503_12_gram2125_run0.bind (run row17503Orientation.signs 8 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a8)) = box17503_12_gram2125_run8 := by decide +kernel

private def box17503_12_gram2125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2125_run8.bind (run row17503Orientation.signs 8 0x4098906292856054607254a16571405182a061207296928551a4954354a1))).map Grid.toRows)
private def box17503_12_gram2125_run16 : Option (Grid 11) := box17503_12_gram2125_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2125_run16_eq : (box17503_12_gram2125_run8.bind (run row17503Orientation.signs 8 0x4098906292856054607254a16571405182a061207296928551a4954354a1)) = box17503_12_gram2125_run16 := by decide +kernel

private def box17503_12_gram2125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2125_run16.bind (run row17503Orientation.signs 7 0x4098906292856054607254a16571))).map Grid.toRows)
private def box17503_12_gram2125_run24 : Option (Grid 11) := box17503_12_gram2125_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2125_run24_eq : (box17503_12_gram2125_run16.bind (run row17503Orientation.signs 7 0x4098906292856054607254a16571)) = box17503_12_gram2125_run24 := by decide +kernel

private theorem box17503_12_gram2125_run : box17503_12_gram2124_left.bind (run row17503Orientation.signs 31 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a870a850a887a3a94384a1a381a081a251) = box17503_12_gram2125_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a870a850a887a3a94384a1a381a081a251 box17503_12_gram2125_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a8 box17503_12_gram2125_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4098906292856054607254a16571405182a061207296928551a4954354a1 box17503_12_gram2125_run16_eq (box17503_12_gram2125_run24_eq)))

def box17503_12_gram2125 : Tree 11 := .close 31 0x4098906292856054607254a16571405182a061207296928551a4954354a14381a25182a0215097a875a853a851a870a850a887a3a94384a1a381a081a251
private theorem box17503_12_gram2125_checked : box17503_12_gram2125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2124_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2125_run (by decide +kernel)

private def box17503_12_gram2126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2124_right.bind (run row17503Orientation.signs 8 0x84909052405190a8928551a4a943954354a1438182a053a851a850a851a484a154a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2126_run0 : Option (Grid 11) := box17503_12_gram2126_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2126_run0_eq : (box17503_12_gram2124_right.bind (run row17503Orientation.signs 8 0x84909052405190a8928551a4a943954354a1438182a053a851a850a851a484a154a1a381a081a251)) = box17503_12_gram2126_run0 := by decide +kernel

private def box17503_12_gram2126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2126_run0.bind (run row17503Orientation.signs 8 0x84909052405190a8928551a4a943954354a1438182a053a8))).map Grid.toRows)
private def box17503_12_gram2126_run8 : Option (Grid 11) := box17503_12_gram2126_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2126_run8_eq : (box17503_12_gram2126_run0.bind (run row17503Orientation.signs 8 0x84909052405190a8928551a4a943954354a1438182a053a8)) = box17503_12_gram2126_run8 := by decide +kernel

private def box17503_12_gram2126_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2126_run8.bind (run row17503Orientation.signs 4 0x84909052405190a8))).map Grid.toRows)
private def box17503_12_gram2126_run16 : Option (Grid 11) := box17503_12_gram2126_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2126_run16_eq : (box17503_12_gram2126_run8.bind (run row17503Orientation.signs 4 0x84909052405190a8)) = box17503_12_gram2126_run16 := by decide +kernel

private theorem box17503_12_gram2126_run : box17503_12_gram2124_right.bind (run row17503Orientation.signs 20 0x84909052405190a8928551a4a943954354a1438182a053a851a850a851a484a154a1a381a081a251) = box17503_12_gram2126_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x84909052405190a8928551a4a943954354a1438182a053a851a850a851a484a154a1a381a081a251 box17503_12_gram2126_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x84909052405190a8928551a4a943954354a1438182a053a8 box17503_12_gram2126_run8_eq (box17503_12_gram2126_run16_eq))

def box17503_12_gram2126 : Tree 11 := .close 20 0x84909052405190a8928551a4a943954354a1438182a053a851a850a851a484a154a1a381a081a251
private theorem box17503_12_gram2126_checked : box17503_12_gram2126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2124_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2126_run (by decide +kernel)

def box17503_12_gram2124 : Tree 11 := .split 9 0x21303254425151a454a195a853a851a8a285 1 10 (156310979914501) box17503_12_gram2125 box17503_12_gram2126
private theorem box17503_12_gram2124_checked : box17503_12_gram2124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2122_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2124_run box17503_12_gram2124_left_eq box17503_12_gram2124_right_eq box17503_12_gram2125_checked box17503_12_gram2126_checked

def box17503_12_gram2122 : Tree 11 := .split 11 0x93a843819081a9419184918384a1a381938150818031 8 10 (-19612408882595) box17503_12_gram2123 box17503_12_gram2124
private theorem box17503_12_gram2122_checked : box17503_12_gram2122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2118_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2122_run box17503_12_gram2122_left_eq box17503_12_gram2122_right_eq box17503_12_gram2123_checked box17503_12_gram2124_checked

def box17503_12_gram2118 : Tree 11 := .split 1 0x51a4 1 8 (163608991697155) box17503_12_gram2119 box17503_12_gram2122
private theorem box17503_12_gram2118_checked : box17503_12_gram2118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2117_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2118_run box17503_12_gram2118_left_eq box17503_12_gram2118_right_eq box17503_12_gram2119_checked box17503_12_gram2122_checked

private def box17503_12_gram2127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2117_right.bind (run row17503Orientation.signs 8 0xa251904191a451a454a151a451a8a041))).map Grid.toRows)
private def box17503_12_gram2127_run0 : Option (Grid 11) := box17503_12_gram2127_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2127_run0_eq : (box17503_12_gram2117_right.bind (run row17503Orientation.signs 8 0xa251904191a451a454a151a451a8a041)) = box17503_12_gram2127_run0 := by decide +kernel

private theorem box17503_12_gram2127_run : box17503_12_gram2117_right.bind (run row17503Orientation.signs 8 0xa251904191a451a454a151a451a8a041) = box17503_12_gram2127_run0 :=
  box17503_12_gram2127_run0_eq

private def box17503_12_gram2127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2127_run0 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2127_left : Option (Grid 11) := box17503_12_gram2127_leftRows.map Grid.ofRows
private theorem box17503_12_gram2127_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2127_run0 0 0 1 8 (163608991697155) false = box17503_12_gram2127_left := by decide +kernel

private def box17503_12_gram2127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2127_run0 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2127_right : Option (Grid 11) := box17503_12_gram2127_rightRows.map Grid.ofRows
private theorem box17503_12_gram2127_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2127_run0 0 0 1 8 (163608991697155) true = box17503_12_gram2127_right := by decide +kernel

private def box17503_12_gram2128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2127_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a89184918384a1a3819381a08150818031))).map Grid.toRows)
private def box17503_12_gram2128_run0 : Option (Grid 11) := box17503_12_gram2128_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2128_run0_eq : (box17503_12_gram2127_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a89184918384a1a3819381a08150818031)) = box17503_12_gram2128_run0 := by decide +kernel

private def box17503_12_gram2128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a8))).map Grid.toRows)
private def box17503_12_gram2128_run8 : Option (Grid 11) := box17503_12_gram2128_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2128_run8_eq : (box17503_12_gram2128_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a8)) = box17503_12_gram2128_run8 := by decide +kernel

private def box17503_12_gram2128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a1))).map Grid.toRows)
private def box17503_12_gram2128_run16 : Option (Grid 11) := box17503_12_gram2128_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2128_run16_eq : (box17503_12_gram2128_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a1)) = box17503_12_gram2128_run16 := by decide +kernel

private def box17503_12_gram2128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a285))).map Grid.toRows)
private def box17503_12_gram2128_run24 : Option (Grid 11) := box17503_12_gram2128_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2128_run24_eq : (box17503_12_gram2128_run16.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a285)) = box17503_12_gram2128_run24 := by decide +kernel

private def box17503_12_gram2128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_12_gram2128_run32 : Option (Grid 11) := box17503_12_gram2128_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2128_run32_eq : (box17503_12_gram2128_run24.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285)) = box17503_12_gram2128_run32 := by decide +kernel

private def box17503_12_gram2128_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_run32.bind (run row17503Orientation.signs 3 0xa28582a0a285))).map Grid.toRows)
private def box17503_12_gram2128_run40 : Option (Grid 11) := box17503_12_gram2128_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2128_run40_eq : (box17503_12_gram2128_run32.bind (run row17503Orientation.signs 3 0xa28582a0a285)) = box17503_12_gram2128_run40 := by decide +kernel

private theorem box17503_12_gram2128_run : box17503_12_gram2127_left.bind (run row17503Orientation.signs 43 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a89184918384a1a3819381a08150818031) = box17503_12_gram2128_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a89184918384a1a3819381a08150818031 box17503_12_gram2128_run0_eq (run_from_eq row17503Orientation.signs 8 27 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a8 box17503_12_gram2128_run8_eq (run_from_eq row17503Orientation.signs 8 19 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a1 box17503_12_gram2128_run16_eq (run_from_eq row17503Orientation.signs 8 11 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a285 box17503_12_gram2128_run24_eq (run_from_eq row17503Orientation.signs 8 3 0xa28582a0a28582a0a28582a0a28582a0a28582a0a285 box17503_12_gram2128_run32_eq (box17503_12_gram2128_run40_eq)))))

private def box17503_12_gram2128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2128_run40 0 0 1 10 (168738122735583) false).map Grid.toRows)
private def box17503_12_gram2128_left : Option (Grid 11) := box17503_12_gram2128_leftRows.map Grid.ofRows
private theorem box17503_12_gram2128_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2128_run40 0 0 1 10 (168738122735583) false = box17503_12_gram2128_left := by decide +kernel

private def box17503_12_gram2128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2128_run40 0 0 1 10 (168738122735583) true).map Grid.toRows)
private def box17503_12_gram2128_right : Option (Grid 11) := box17503_12_gram2128_rightRows.map Grid.ofRows
private theorem box17503_12_gram2128_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2128_run40 0 0 1 10 (168738122735583) true = box17503_12_gram2128_right := by decide +kernel

private def box17503_12_gram2129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_left.bind (run row17503Orientation.signs 8 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184a943954384a154a140a1a381a08182a0))).map Grid.toRows)
private def box17503_12_gram2129_run0 : Option (Grid 11) := box17503_12_gram2129_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2129_run0_eq : (box17503_12_gram2128_left.bind (run row17503Orientation.signs 8 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184a943954384a154a140a1a381a08182a0)) = box17503_12_gram2129_run0 := by decide +kernel

private def box17503_12_gram2129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2129_run0.bind (run row17503Orientation.signs 8 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184))).map Grid.toRows)
private def box17503_12_gram2129_run8 : Option (Grid 11) := box17503_12_gram2129_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2129_run8_eq : (box17503_12_gram2129_run0.bind (run row17503Orientation.signs 8 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184)) = box17503_12_gram2129_run8 := by decide +kernel

private def box17503_12_gram2129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2129_run8.bind (run row17503Orientation.signs 8 0x80944093905295419580918092a8a28551a491835092905254a14381))).map Grid.toRows)
private def box17503_12_gram2129_run16 : Option (Grid 11) := box17503_12_gram2129_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2129_run16_eq : (box17503_12_gram2129_run8.bind (run row17503Orientation.signs 8 0x80944093905295419580918092a8a28551a491835092905254a14381)) = box17503_12_gram2129_run16 := by decide +kernel

private def box17503_12_gram2129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2129_run16.bind (run row17503Orientation.signs 6 0x809440939052954195809180))).map Grid.toRows)
private def box17503_12_gram2129_run24 : Option (Grid 11) := box17503_12_gram2129_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2129_run24_eq : (box17503_12_gram2129_run16.bind (run row17503Orientation.signs 6 0x809440939052954195809180)) = box17503_12_gram2129_run24 := by decide +kernel

private theorem box17503_12_gram2129_run : box17503_12_gram2128_left.bind (run row17503Orientation.signs 30 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184a943954384a154a140a1a381a08182a0) = box17503_12_gram2129_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184a943954384a154a140a1a381a08182a0 box17503_12_gram2129_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184 box17503_12_gram2129_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905295419580918092a8a28551a491835092905254a14381 box17503_12_gram2129_run16_eq (box17503_12_gram2129_run24_eq)))

def box17503_12_gram2129 : Tree 11 := .close 30 0x80944093905295419580918092a8a28551a491835092905254a1438182a093a892a851a890a850a8a2859184a943954384a154a140a1a381a08182a0
private theorem box17503_12_gram2129_checked : box17503_12_gram2129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2128_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2129_run (by decide +kernel)

private def box17503_12_gram2130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2128_right.bind (run row17503Orientation.signs 8 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a49184a943954384a154a1a381a04182a0))).map Grid.toRows)
private def box17503_12_gram2130_run0 : Option (Grid 11) := box17503_12_gram2130_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2130_run0_eq : (box17503_12_gram2128_right.bind (run row17503Orientation.signs 8 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a49184a943954384a154a1a381a04182a0)) = box17503_12_gram2130_run0 := by decide +kernel

private def box17503_12_gram2130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2130_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a4))).map Grid.toRows)
private def box17503_12_gram2130_run8 : Option (Grid 11) := box17503_12_gram2130_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2130_run8_eq : (box17503_12_gram2130_run0.bind (run row17503Orientation.signs 8 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a4)) = box17503_12_gram2130_run8 := by decide +kernel

private def box17503_12_gram2130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2130_run8.bind (run row17503Orientation.signs 8 0x905292a1a9419541a290a980958091802150))).map Grid.toRows)
private def box17503_12_gram2130_run16 : Option (Grid 11) := box17503_12_gram2130_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2130_run16_eq : (box17503_12_gram2130_run8.bind (run row17503Orientation.signs 8 0x905292a1a9419541a290a980958091802150)) = box17503_12_gram2130_run16 := by decide +kernel

private def box17503_12_gram2130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2130_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_12_gram2130_run24 : Option (Grid 11) := box17503_12_gram2130_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2130_run24_eq : (box17503_12_gram2130_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_12_gram2130_run24 := by decide +kernel

private theorem box17503_12_gram2130_run : box17503_12_gram2128_right.bind (run row17503Orientation.signs 25 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a49184a943954384a154a1a381a04182a0) = box17503_12_gram2130_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a49184a943954384a154a1a381a04182a0 box17503_12_gram2130_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a4 box17503_12_gram2130_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a1a9419541a290a980958091802150 box17503_12_gram2130_run16_eq (box17503_12_gram2130_run24_eq)))

def box17503_12_gram2130 : Tree 11 := .close 25 0x905292a1a9419541a290a9809580918021505092905292a851a890a850a8a28551a49184a943954384a154a1a381a04182a0
private theorem box17503_12_gram2130_checked : box17503_12_gram2130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2128_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2130_run (by decide +kernel)

def box17503_12_gram2128 : Tree 11 := .split 43 0xa28582a0a28582a0a28582a0a28582a0a28582a0a28582a0a285928551a4954354a182a0a28582a0a28582a093a8a28551a4a94354a182a093a8a2854381a94182a053a851a89184918384a1a3819381a08150818031 1 10 (168738122735583) box17503_12_gram2129 box17503_12_gram2130
private theorem box17503_12_gram2128_checked : box17503_12_gram2128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2127_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2128_run box17503_12_gram2128_left_eq box17503_12_gram2128_right_eq box17503_12_gram2129_checked box17503_12_gram2130_checked

private def box17503_12_gram2131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2127_right.bind (run row17503Orientation.signs 8 0x93a851a454a193814381a94151a89184918384a18031))).map Grid.toRows)
private def box17503_12_gram2131_run0 : Option (Grid 11) := box17503_12_gram2131_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2131_run0_eq : (box17503_12_gram2127_right.bind (run row17503Orientation.signs 8 0x93a851a454a193814381a94151a89184918384a18031)) = box17503_12_gram2131_run0 := by decide +kernel

private def box17503_12_gram2131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2131_run0.bind (run row17503Orientation.signs 3 0x93a851a454a1))).map Grid.toRows)
private def box17503_12_gram2131_run8 : Option (Grid 11) := box17503_12_gram2131_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2131_run8_eq : (box17503_12_gram2131_run0.bind (run row17503Orientation.signs 3 0x93a851a454a1)) = box17503_12_gram2131_run8 := by decide +kernel

private theorem box17503_12_gram2131_run : box17503_12_gram2127_right.bind (run row17503Orientation.signs 11 0x93a851a454a193814381a94151a89184918384a18031) = box17503_12_gram2131_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a851a454a193814381a94151a89184918384a18031 box17503_12_gram2131_run0_eq (box17503_12_gram2131_run8_eq)

private def box17503_12_gram2131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2131_run8 0 0 1 10 (168738122735583) false).map Grid.toRows)
private def box17503_12_gram2131_left : Option (Grid 11) := box17503_12_gram2131_leftRows.map Grid.ofRows
private theorem box17503_12_gram2131_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2131_run8 0 0 1 10 (168738122735583) false = box17503_12_gram2131_left := by decide +kernel

private def box17503_12_gram2131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2131_run8 0 0 1 10 (168738122735583) true).map Grid.toRows)
private def box17503_12_gram2131_right : Option (Grid 11) := box17503_12_gram2131_rightRows.map Grid.ofRows
private theorem box17503_12_gram2131_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2131_run8 0 0 1 10 (168738122735583) true = box17503_12_gram2131_right := by decide +kernel

private def box17503_12_gram2132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2131_left.bind (run row17503Orientation.signs 8 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a49184a94384a154a140a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2132_run0 : Option (Grid 11) := box17503_12_gram2132_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2132_run0_eq : (box17503_12_gram2131_left.bind (run row17503Orientation.signs 8 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a49184a94384a154a140a1a381a081a251)) = box17503_12_gram2132_run0 := by decide +kernel

private def box17503_12_gram2132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2132_run0.bind (run row17503Orientation.signs 8 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a4))).map Grid.toRows)
private def box17503_12_gram2132_run8 : Option (Grid 11) := box17503_12_gram2132_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2132_run8_eq : (box17503_12_gram2132_run0.bind (run row17503Orientation.signs 8 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a4)) = box17503_12_gram2132_run8 := by decide +kernel

private def box17503_12_gram2132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2132_run8.bind (run row17503Orientation.signs 8 0x809440939052954184909180905254a1508190a8928551a49183a9439543))).map Grid.toRows)
private def box17503_12_gram2132_run16 : Option (Grid 11) := box17503_12_gram2132_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2132_run16_eq : (box17503_12_gram2132_run8.bind (run row17503Orientation.signs 8 0x809440939052954184909180905254a1508190a8928551a49183a9439543)) = box17503_12_gram2132_run16 := by decide +kernel

private def box17503_12_gram2132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2132_run16.bind (run row17503Orientation.signs 7 0x8094409390529541849091809052))).map Grid.toRows)
private def box17503_12_gram2132_run24 : Option (Grid 11) := box17503_12_gram2132_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2132_run24_eq : (box17503_12_gram2132_run16.bind (run row17503Orientation.signs 7 0x8094409390529541849091809052)) = box17503_12_gram2132_run24 := by decide +kernel

private theorem box17503_12_gram2132_run : box17503_12_gram2131_left.bind (run row17503Orientation.signs 31 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a49184a94384a154a140a1a381a081a251) = box17503_12_gram2132_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a49184a94384a154a140a1a381a081a251 box17503_12_gram2132_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a4 box17503_12_gram2132_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x809440939052954184909180905254a1508190a8928551a49183a9439543 box17503_12_gram2132_run16_eq (box17503_12_gram2132_run24_eq)))

def box17503_12_gram2132 : Tree 11 := .close 31 0x809440939052954184909180905254a1508190a8928551a49183a943954354a1438182a093a853a851a850a851a49184a94384a154a140a1a381a081a251
private theorem box17503_12_gram2132_checked : box17503_12_gram2132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2131_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2132_run (by decide +kernel)

private def box17503_12_gram2133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2131_right.bind (run row17503Orientation.signs 8 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a851a851a4a94384a154a1a381a081a251))).map Grid.toRows)
private def box17503_12_gram2133_run0 : Option (Grid 11) := box17503_12_gram2133_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2133_run0_eq : (box17503_12_gram2131_right.bind (run row17503Orientation.signs 8 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a851a851a4a94384a154a1a381a081a251)) = box17503_12_gram2133_run0 := by decide +kernel

private def box17503_12_gram2133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2133_run0.bind (run row17503Orientation.signs 8 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a8))).map Grid.toRows)
private def box17503_12_gram2133_run8 : Option (Grid 11) := box17503_12_gram2133_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2133_run8_eq : (box17503_12_gram2133_run0.bind (run row17503Orientation.signs 8 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a8)) = box17503_12_gram2133_run8 := by decide +kernel

private def box17503_12_gram2133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2133_run8.bind (run row17503Orientation.signs 8 0x40988094905250814051503190a8928551a4))).map Grid.toRows)
private def box17503_12_gram2133_run16 : Option (Grid 11) := box17503_12_gram2133_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2133_run16_eq : (box17503_12_gram2133_run8.bind (run row17503Orientation.signs 8 0x40988094905250814051503190a8928551a4)) = box17503_12_gram2133_run16 := by decide +kernel

private def box17503_12_gram2133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2133_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_12_gram2133_run24 : Option (Grid 11) := box17503_12_gram2133_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2133_run24_eq : (box17503_12_gram2133_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_12_gram2133_run24 := by decide +kernel

private theorem box17503_12_gram2133_run : box17503_12_gram2131_right.bind (run row17503Orientation.signs 25 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a851a851a4a94384a154a1a381a081a251) = box17503_12_gram2133_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a851a851a4a94384a154a1a381a081a251 box17503_12_gram2133_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a8 box17503_12_gram2133_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x40988094905250814051503190a8928551a4 box17503_12_gram2133_run16_eq (box17503_12_gram2133_run24_eq)))

def box17503_12_gram2133 : Tree 11 := .close 25 0x40988094905250814051503190a8928551a4954354a153814381508182a093a853a851a851a4a94384a154a1a381a081a251
private theorem box17503_12_gram2133_checked : box17503_12_gram2133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2131_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2133_run (by decide +kernel)

def box17503_12_gram2131 : Tree 11 := .split 11 0x93a851a454a193814381a94151a89184918384a18031 1 10 (168738122735583) box17503_12_gram2132 box17503_12_gram2133
private theorem box17503_12_gram2131_checked : box17503_12_gram2131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2127_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2131_run box17503_12_gram2131_left_eq box17503_12_gram2131_right_eq box17503_12_gram2132_checked box17503_12_gram2133_checked

def box17503_12_gram2127 : Tree 11 := .split 8 0xa251904191a451a454a151a451a8a041 1 8 (163608991697155) box17503_12_gram2128 box17503_12_gram2131
private theorem box17503_12_gram2127_checked : box17503_12_gram2127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2117_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2127_run box17503_12_gram2127_left_eq box17503_12_gram2127_right_eq box17503_12_gram2128_checked box17503_12_gram2131_checked

def box17503_12_gram2117 : Tree 11 := .split 2 0x95a8a285 1 10 (162524551325042) box17503_12_gram2118 box17503_12_gram2127
private theorem box17503_12_gram2117_checked : box17503_12_gram2117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2116_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2117_run box17503_12_gram2117_left_eq box17503_12_gram2117_right_eq box17503_12_gram2118_checked box17503_12_gram2127_checked

private def box17503_12_gram2134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2116_right.bind (run row17503Orientation.signs 6 0x95a875a853a887a5a2859041))).map Grid.toRows)
private def box17503_12_gram2134_run0 : Option (Grid 11) := box17503_12_gram2134_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2134_run0_eq : (box17503_12_gram2116_right.bind (run row17503Orientation.signs 6 0x95a875a853a887a5a2859041)) = box17503_12_gram2134_run0 := by decide +kernel

private theorem box17503_12_gram2134_run : box17503_12_gram2116_right.bind (run row17503Orientation.signs 6 0x95a875a853a887a5a2859041) = box17503_12_gram2134_run0 :=
  box17503_12_gram2134_run0_eq

private def box17503_12_gram2134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2134_run0 0 0 1 10 (162524551325042) false).map Grid.toRows)
private def box17503_12_gram2134_left : Option (Grid 11) := box17503_12_gram2134_leftRows.map Grid.ofRows
private theorem box17503_12_gram2134_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2134_run0 0 0 1 10 (162524551325042) false = box17503_12_gram2134_left := by decide +kernel

private def box17503_12_gram2134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2134_run0 0 0 1 10 (162524551325042) true).map Grid.toRows)
private def box17503_12_gram2134_right : Option (Grid 11) := box17503_12_gram2134_rightRows.map Grid.ofRows
private theorem box17503_12_gram2134_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2134_run0 0 0 1 10 (162524551325042) true = box17503_12_gram2134_right := by decide +kernel

private def box17503_12_gram2135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2134_left.bind (run row17503Orientation.signs 8 0x3254918354a14251213051a4325454a1425151a454a1938151a851a4918484a154a1))).map Grid.toRows)
private def box17503_12_gram2135_run0 : Option (Grid 11) := box17503_12_gram2135_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2135_run0_eq : (box17503_12_gram2134_left.bind (run row17503Orientation.signs 8 0x3254918354a14251213051a4325454a1425151a454a1938151a851a4918484a154a1)) = box17503_12_gram2135_run0 := by decide +kernel

private def box17503_12_gram2135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2135_run0.bind (run row17503Orientation.signs 8 0x3254918354a14251213051a4325454a14251))).map Grid.toRows)
private def box17503_12_gram2135_run8 : Option (Grid 11) := box17503_12_gram2135_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2135_run8_eq : (box17503_12_gram2135_run0.bind (run row17503Orientation.signs 8 0x3254918354a14251213051a4325454a14251)) = box17503_12_gram2135_run8 := by decide +kernel

private def box17503_12_gram2135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2135_run8.bind (run row17503Orientation.signs 1 0x3254))).map Grid.toRows)
private def box17503_12_gram2135_run16 : Option (Grid 11) := box17503_12_gram2135_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2135_run16_eq : (box17503_12_gram2135_run8.bind (run row17503Orientation.signs 1 0x3254)) = box17503_12_gram2135_run16 := by decide +kernel

private theorem box17503_12_gram2135_run : box17503_12_gram2134_left.bind (run row17503Orientation.signs 17 0x3254918354a14251213051a4325454a1425151a454a1938151a851a4918484a154a1) = box17503_12_gram2135_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x3254918354a14251213051a4325454a1425151a454a1938151a851a4918484a154a1 box17503_12_gram2135_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x3254918354a14251213051a4325454a14251 box17503_12_gram2135_run8_eq (box17503_12_gram2135_run16_eq))

private def box17503_12_gram2135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2135_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2135_left : Option (Grid 11) := box17503_12_gram2135_leftRows.map Grid.ofRows
private theorem box17503_12_gram2135_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2135_run16 0 0 1 8 (163608991697155) false = box17503_12_gram2135_left := by decide +kernel

private def box17503_12_gram2135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2135_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2135_right : Option (Grid 11) := box17503_12_gram2135_rightRows.map Grid.ofRows
private theorem box17503_12_gram2135_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2135_run16 0 0 1 8 (163608991697155) true = box17503_12_gram2135_right := by decide +kernel

private def box17503_12_gram2136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2135_left.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a3814381a081a2514251a941803121306120))).map Grid.toRows)
private def box17503_12_gram2136_run0 : Option (Grid 11) := box17503_12_gram2136_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run0_eq : (box17503_12_gram2135_left.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a3814381a081a2514251a941803121306120)) = box17503_12_gram2136_run0 := by decide +kernel

private def box17503_12_gram2136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2136_run0.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a381))).map Grid.toRows)
private def box17503_12_gram2136_run8 : Option (Grid 11) := box17503_12_gram2136_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run8_eq : (box17503_12_gram2136_run0.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a381)) = box17503_12_gram2136_run8 := by decide +kernel

private def box17503_12_gram2136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2136_run8.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a8))).map Grid.toRows)
private def box17503_12_gram2136_run16 : Option (Grid 11) := box17503_12_gram2136_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run16_eq : (box17503_12_gram2136_run8.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a8)) = box17503_12_gram2136_run16 := by decide +kernel

private def box17503_12_gram2136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2136_run16.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a1))).map Grid.toRows)
private def box17503_12_gram2136_run24 : Option (Grid 11) := box17503_12_gram2136_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run24_eq : (box17503_12_gram2136_run16.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a1)) = box17503_12_gram2136_run24 := by decide +kernel

private def box17503_12_gram2136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2136_run24.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a06450))).map Grid.toRows)
private def box17503_12_gram2136_run32 : Option (Grid 11) := box17503_12_gram2136_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run32_eq : (box17503_12_gram2136_run24.bind (run row17503Orientation.signs 8 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a06450)) = box17503_12_gram2136_run32 := by decide +kernel

private def box17503_12_gram2136_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2136_run32.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321063942193645032402130))).map Grid.toRows)
private def box17503_12_gram2136_run40 : Option (Grid 11) := box17503_12_gram2136_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run40_eq : (box17503_12_gram2136_run32.bind (run row17503Orientation.signs 8 0x421040982154429390626032425192312130321063942193645032402130)) = box17503_12_gram2136_run40 := by decide +kernel

private def box17503_12_gram2136_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2136_run40.bind (run row17503Orientation.signs 7 0x4210409821544293906260324251))).map Grid.toRows)
private def box17503_12_gram2136_run48 : Option (Grid 11) := box17503_12_gram2136_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2136_run48_eq : (box17503_12_gram2136_run40.bind (run row17503Orientation.signs 7 0x4210409821544293906260324251)) = box17503_12_gram2136_run48 := by decide +kernel

private theorem box17503_12_gram2136_run : box17503_12_gram2135_left.bind (run row17503Orientation.signs 55 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a3814381a081a2514251a941803121306120) = box17503_12_gram2136_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a3814381a081a2514251a941803121306120 box17503_12_gram2136_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a381 box17503_12_gram2136_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a8 box17503_12_gram2136_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a1 box17503_12_gram2136_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a06450 box17503_12_gram2136_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x421040982154429390626032425192312130321063942193645032402130 box17503_12_gram2136_run40_eq (box17503_12_gram2136_run48_eq))))))

def box17503_12_gram2136 : Tree 11 := .close 55 0x42104098215442939062603242519231213032106394219364503240213042963285657142514051923182a064502130612093a8328551a49184a94354a143816571a251405184a082a0213075a893a853a851a850a8325487a340a1a3814381a081a2514251a941803121306120
private theorem box17503_12_gram2136_checked : box17503_12_gram2136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2135_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2136_run (by decide +kernel)

private def box17503_12_gram2137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2135_right.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a8918484a1a381a0815081a941803121306120))).map Grid.toRows)
private def box17503_12_gram2137_run0 : Option (Grid 11) := box17503_12_gram2137_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2137_run0_eq : (box17503_12_gram2135_right.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a8918484a1a381a0815081a941803121306120)) = box17503_12_gram2137_run0 := by decide +kernel

private def box17503_12_gram2137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2137_run0.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a89184))).map Grid.toRows)
private def box17503_12_gram2137_run8 : Option (Grid 11) := box17503_12_gram2137_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2137_run8_eq : (box17503_12_gram2137_run0.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a89184)) = box17503_12_gram2137_run8 := by decide +kernel

private def box17503_12_gram2137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2137_run8.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a14381))).map Grid.toRows)
private def box17503_12_gram2137_run16 : Option (Grid 11) := box17503_12_gram2137_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2137_run16_eq : (box17503_12_gram2137_run8.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a14381)) = box17503_12_gram2137_run16 := by decide +kernel

private def box17503_12_gram2137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2137_run16.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a84296325442514051))).map Grid.toRows)
private def box17503_12_gram2137_run24 : Option (Grid 11) := box17503_12_gram2137_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2137_run24_eq : (box17503_12_gram2137_run16.bind (run row17503Orientation.signs 8 0xa142a251213032102154429392313240213042969243425164503240213093a84296325442514051)) = box17503_12_gram2137_run24 := by decide +kernel

private def box17503_12_gram2137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2137_run24.bind (run row17503Orientation.signs 8 0xa142a2512130321021544293923132402130429692434251))).map Grid.toRows)
private def box17503_12_gram2137_run32 : Option (Grid 11) := box17503_12_gram2137_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2137_run32_eq : (box17503_12_gram2137_run24.bind (run row17503Orientation.signs 8 0xa142a2512130321021544293923132402130429692434251)) = box17503_12_gram2137_run32 := by decide +kernel

private def box17503_12_gram2137_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2137_run32.bind (run row17503Orientation.signs 4 0xa142a25121303210))).map Grid.toRows)
private def box17503_12_gram2137_run40 : Option (Grid 11) := box17503_12_gram2137_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2137_run40_eq : (box17503_12_gram2137_run32.bind (run row17503Orientation.signs 4 0xa142a25121303210)) = box17503_12_gram2137_run40 := by decide +kernel

private theorem box17503_12_gram2137_run : box17503_12_gram2135_right.bind (run row17503Orientation.signs 44 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a8918484a1a381a0815081a941803121306120) = box17503_12_gram2137_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a8918484a1a381a0815081a941803121306120 box17503_12_gram2137_run0_eq (run_from_eq row17503Orientation.signs 8 28 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a89184 box17503_12_gram2137_run8_eq (run_from_eq row17503Orientation.signs 8 20 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a14381 box17503_12_gram2137_run16_eq (run_from_eq row17503Orientation.signs 8 12 0xa142a251213032102154429392313240213042969243425164503240213093a84296325442514051 box17503_12_gram2137_run24_eq (run_from_eq row17503Orientation.signs 8 4 0xa142a2512130321021544293923132402130429692434251 box17503_12_gram2137_run32_eq (box17503_12_gram2137_run40_eq)))))

def box17503_12_gram2137 : Tree 11 := .close 44 0xa142a251213032102154429392313240213042969243425164503240213093a8429632544251405192316450213032549183a94354a1438165714251405193a853a851a850a8918484a1a381a0815081a941803121306120
private theorem box17503_12_gram2137_checked : box17503_12_gram2137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2135_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2137_run (by decide +kernel)

def box17503_12_gram2135 : Tree 11 := .split 17 0x3254918354a14251213051a4325454a1425151a454a1938151a851a4918484a154a1 1 8 (163608991697155) box17503_12_gram2136 box17503_12_gram2137
private theorem box17503_12_gram2135_checked : box17503_12_gram2135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2134_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2135_run box17503_12_gram2135_left_eq box17503_12_gram2135_right_eq box17503_12_gram2136_checked box17503_12_gram2137_checked

private def box17503_12_gram2138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2134_right.bind (run row17503Orientation.signs 8 0x51a432544251213093a8325454a14251a94151a4918354a1938151a851a4918484a1a371a041))).map Grid.toRows)
private def box17503_12_gram2138_run0 : Option (Grid 11) := box17503_12_gram2138_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2138_run0_eq : (box17503_12_gram2134_right.bind (run row17503Orientation.signs 8 0x51a432544251213093a8325454a14251a94151a4918354a1938151a851a4918484a1a371a041)) = box17503_12_gram2138_run0 := by decide +kernel

private def box17503_12_gram2138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2138_run0.bind (run row17503Orientation.signs 8 0x51a432544251213093a8325454a14251a94151a49183))).map Grid.toRows)
private def box17503_12_gram2138_run8 : Option (Grid 11) := box17503_12_gram2138_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2138_run8_eq : (box17503_12_gram2138_run0.bind (run row17503Orientation.signs 8 0x51a432544251213093a8325454a14251a94151a49183)) = box17503_12_gram2138_run8 := by decide +kernel

private def box17503_12_gram2138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2138_run8.bind (run row17503Orientation.signs 3 0x51a432544251))).map Grid.toRows)
private def box17503_12_gram2138_run16 : Option (Grid 11) := box17503_12_gram2138_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2138_run16_eq : (box17503_12_gram2138_run8.bind (run row17503Orientation.signs 3 0x51a432544251)) = box17503_12_gram2138_run16 := by decide +kernel

private theorem box17503_12_gram2138_run : box17503_12_gram2134_right.bind (run row17503Orientation.signs 19 0x51a432544251213093a8325454a14251a94151a4918354a1938151a851a4918484a1a371a041) = box17503_12_gram2138_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x51a432544251213093a8325454a14251a94151a4918354a1938151a851a4918484a1a371a041 box17503_12_gram2138_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x51a432544251213093a8325454a14251a94151a49183 box17503_12_gram2138_run8_eq (box17503_12_gram2138_run16_eq))

private def box17503_12_gram2138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2138_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram2138_left : Option (Grid 11) := box17503_12_gram2138_leftRows.map Grid.ofRows
private theorem box17503_12_gram2138_left_eq : splitChild? row17503Orientation.signs box17503_12_gram2138_run16 0 0 1 8 (163608991697155) false = box17503_12_gram2138_left := by decide +kernel

private def box17503_12_gram2138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram2138_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram2138_right : Option (Grid 11) := box17503_12_gram2138_rightRows.map Grid.ofRows
private theorem box17503_12_gram2138_right_eq : splitChild? row17503Orientation.signs box17503_12_gram2138_run16 0 0 1 8 (163608991697155) true = box17503_12_gram2138_right := by decide +kernel

private def box17503_12_gram2139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2138_left.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a89184325484a1a3814381a081a251425180312130))).map Grid.toRows)
private def box17503_12_gram2139_run0 : Option (Grid 11) := box17503_12_gram2139_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run0_eq : (box17503_12_gram2138_left.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a89184325484a1a3814381a081a251425180312130)) = box17503_12_gram2139_run0 := by decide +kernel

private def box17503_12_gram2139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2139_run0.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a891843254))).map Grid.toRows)
private def box17503_12_gram2139_run8 : Option (Grid 11) := box17503_12_gram2139_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run8_eq : (box17503_12_gram2139_run0.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a891843254)) = box17503_12_gram2139_run8 := by decide +kernel

private def box17503_12_gram2139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2139_run8.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381))).map Grid.toRows)
private def box17503_12_gram2139_run16 : Option (Grid 11) := box17503_12_gram2139_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run16_eq : (box17503_12_gram2139_run8.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381)) = box17503_12_gram2139_run16 := by decide +kernel

private def box17503_12_gram2139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2139_run16.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a0))).map Grid.toRows)
private def box17503_12_gram2139_run24 : Option (Grid 11) := box17503_12_gram2139_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run24_eq : (box17503_12_gram2139_run16.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a0)) = box17503_12_gram2139_run24 := by decide +kernel

private def box17503_12_gram2139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2139_run24.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a8))).map Grid.toRows)
private def box17503_12_gram2139_run32 : Option (Grid 11) := box17503_12_gram2139_run32Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run32_eq : (box17503_12_gram2139_run24.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a8)) = box17503_12_gram2139_run32 := by decide +kernel

private def box17503_12_gram2139_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2139_run32.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193))).map Grid.toRows)
private def box17503_12_gram2139_run40 : Option (Grid 11) := box17503_12_gram2139_run40Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run40_eq : (box17503_12_gram2139_run32.bind (run row17503Orientation.signs 8 0x809490626032923121303210219363929231213032102193213032102193)) = box17503_12_gram2139_run40 := by decide +kernel

private def box17503_12_gram2139_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2139_run40.bind (run row17503Orientation.signs 7 0x8094906260329231213032102193))).map Grid.toRows)
private def box17503_12_gram2139_run48 : Option (Grid 11) := box17503_12_gram2139_run48Rows.map Grid.ofRows
private theorem box17503_12_gram2139_run48_eq : (box17503_12_gram2139_run40.bind (run row17503Orientation.signs 7 0x8094906260329231213032102193)) = box17503_12_gram2139_run48 := by decide +kernel

private theorem box17503_12_gram2139_run : box17503_12_gram2138_left.bind (run row17503Orientation.signs 55 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a89184325484a1a3814381a081a251425180312130) = box17503_12_gram2139_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a89184325484a1a3814381a081a251425180312130 box17503_12_gram2139_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a891843254 box17503_12_gram2139_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381 box17503_12_gram2139_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a0 box17503_12_gram2139_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a8 box17503_12_gram2139_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x809490626032923121303210219363929231213032102193213032102193 box17503_12_gram2139_run40_eq (box17503_12_gram2139_run48_eq))))))

def box17503_12_gram2139 : Tree 11 := .close 55 0x809490626032923121303210219363929231213032102193213032102193324021304296425132a06450213092a854a150816571a2514051923182a032a02130612093a8328551a4a94354a14381a25182a0213053a851a850a89184325484a1a3814381a081a251425180312130
private theorem box17503_12_gram2139_checked : box17503_12_gram2139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2138_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2139_run (by decide +kernel)

private def box17503_12_gram2140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2138_right.bind (run row17503Orientation.signs 8 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_12_gram2140_run0 : Option (Grid 11) := box17503_12_gram2140_run0Rows.map Grid.ofRows
private theorem box17503_12_gram2140_run0_eq : (box17503_12_gram2138_right.bind (run row17503Orientation.signs 8 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031)) = box17503_12_gram2140_run0 := by decide +kernel

private def box17503_12_gram2140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2140_run0.bind (run row17503Orientation.signs 8 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a8))).map Grid.toRows)
private def box17503_12_gram2140_run8 : Option (Grid 11) := box17503_12_gram2140_run8Rows.map Grid.ofRows
private theorem box17503_12_gram2140_run8_eq : (box17503_12_gram2140_run0.bind (run row17503Orientation.signs 8 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a8)) = box17503_12_gram2140_run8 := by decide +kernel

private def box17503_12_gram2140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2140_run8.bind (run row17503Orientation.signs 8 0x54104098509290525081954192a890a882a551a49183))).map Grid.toRows)
private def box17503_12_gram2140_run16 : Option (Grid 11) := box17503_12_gram2140_run16Rows.map Grid.ofRows
private theorem box17503_12_gram2140_run16_eq : (box17503_12_gram2140_run8.bind (run row17503Orientation.signs 8 0x54104098509290525081954192a890a882a551a49183)) = box17503_12_gram2140_run16 := by decide +kernel

private def box17503_12_gram2140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram2140_run16.bind (run row17503Orientation.signs 3 0x541040985092))).map Grid.toRows)
private def box17503_12_gram2140_run24 : Option (Grid 11) := box17503_12_gram2140_run24Rows.map Grid.ofRows
private theorem box17503_12_gram2140_run24_eq : (box17503_12_gram2140_run16.bind (run row17503Orientation.signs 3 0x541040985092)) = box17503_12_gram2140_run24 := by decide +kernel

private theorem box17503_12_gram2140_run : box17503_12_gram2138_right.bind (run row17503Orientation.signs 27 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031) = box17503_12_gram2140_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031 box17503_12_gram2140_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a8 box17503_12_gram2140_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x54104098509290525081954192a890a882a551a49183 box17503_12_gram2140_run16_eq (box17503_12_gram2140_run24_eq)))

def box17503_12_gram2140 : Tree 11 := .close 27 0x54104098509290525081954192a890a882a551a49183a94354a1a2519231215093a891a851a850a8a94384a1a3814381a08150818031
private theorem box17503_12_gram2140_checked : box17503_12_gram2140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2138_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram2140_run (by decide +kernel)

def box17503_12_gram2138 : Tree 11 := .split 19 0x51a432544251213093a8325454a14251a94151a4918354a1938151a851a4918484a1a371a041 1 8 (163608991697155) box17503_12_gram2139 box17503_12_gram2140
private theorem box17503_12_gram2138_checked : box17503_12_gram2138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2134_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2138_run box17503_12_gram2138_left_eq box17503_12_gram2138_right_eq box17503_12_gram2139_checked box17503_12_gram2140_checked

def box17503_12_gram2134 : Tree 11 := .split 6 0x95a875a853a887a5a2859041 1 10 (162524551325042) box17503_12_gram2135 box17503_12_gram2138
private theorem box17503_12_gram2134_checked : box17503_12_gram2134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2116_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2134_run box17503_12_gram2134_left_eq box17503_12_gram2134_right_eq box17503_12_gram2135_checked box17503_12_gram2138_checked

def box17503_12_gram2116 : Tree 11 := .split 1 0x4381 8 10 (-13398837472053) box17503_12_gram2117 box17503_12_gram2134
theorem box17503_12_gram2116_checked : box17503_12_gram2116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram2115_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram2116_run box17503_12_gram2116_left_eq box17503_12_gram2116_right_eq box17503_12_gram2117_checked box17503_12_gram2134_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
