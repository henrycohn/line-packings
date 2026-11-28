module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box02.Bounds

/-! # Gram checks for row 17503 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_2_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram979_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083))).map Grid.toRows)
private def box17503_2_gram1005_run0 : Option (Grid 11) := box17503_2_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1005_run0_eq : (box17503_2_gram979_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083)) = box17503_2_gram1005_run0 := by decide +kernel

private theorem box17503_2_gram1005_run : box17503_2_gram979_right.bind (run row17503Orientation.signs 5 0x84a554a151a451a8a083) = box17503_2_gram1005_run0 :=
  box17503_2_gram1005_run0_eq

private def box17503_2_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1005_run0 0 0 1 8 (170531361739392) false).map Grid.toRows)
private def box17503_2_gram1005_left : Option (Grid 11) := box17503_2_gram1005_leftRows.map Grid.ofRows
private theorem box17503_2_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1005_run0 0 0 1 8 (170531361739392) false = box17503_2_gram1005_left := by decide +kernel

private def box17503_2_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1005_run0 0 0 1 8 (170531361739392) true).map Grid.toRows)
private def box17503_2_gram1005_right : Option (Grid 11) := box17503_2_gram1005_rightRows.map Grid.ofRows
private theorem box17503_2_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1005_run0 0 0 1 8 (170531361739392) true = box17503_2_gram1005_right := by decide +kernel

private def box17503_2_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1005_left.bind (run row17503Orientation.signs 4 0x93814381a0818031))).map Grid.toRows)
private def box17503_2_gram1006_run0 : Option (Grid 11) := box17503_2_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1006_run0_eq : (box17503_2_gram1005_left.bind (run row17503Orientation.signs 4 0x93814381a0818031)) = box17503_2_gram1006_run0 := by decide +kernel

private theorem box17503_2_gram1006_run : box17503_2_gram1005_left.bind (run row17503Orientation.signs 4 0x93814381a0818031) = box17503_2_gram1006_run0 :=
  box17503_2_gram1006_run0_eq

private def box17503_2_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1006_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram1006_left : Option (Grid 11) := box17503_2_gram1006_leftRows.map Grid.ofRows
private theorem box17503_2_gram1006_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1006_run0 0 0 1 10 (156772880508141) false = box17503_2_gram1006_left := by decide +kernel

private def box17503_2_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1006_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram1006_right : Option (Grid 11) := box17503_2_gram1006_rightRows.map Grid.ofRows
private theorem box17503_2_gram1006_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1006_run0 0 0 1 10 (156772880508141) true = box17503_2_gram1006_right := by decide +kernel

private def box17503_2_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1006_left.bind (run row17503Orientation.signs 8 0xa25151a4918354a193a8a9419031a38051a8439851a49184918384a140a1a381a081))).map Grid.toRows)
private def box17503_2_gram1007_run0 : Option (Grid 11) := box17503_2_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1007_run0_eq : (box17503_2_gram1006_left.bind (run row17503Orientation.signs 8 0xa25151a4918354a193a8a9419031a38051a8439851a49184918384a140a1a381a081)) = box17503_2_gram1007_run0 := by decide +kernel

private def box17503_2_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1007_run0.bind (run row17503Orientation.signs 8 0xa25151a4918354a193a8a9419031a38051a8))).map Grid.toRows)
private def box17503_2_gram1007_run8 : Option (Grid 11) := box17503_2_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1007_run8_eq : (box17503_2_gram1007_run0.bind (run row17503Orientation.signs 8 0xa25151a4918354a193a8a9419031a38051a8)) = box17503_2_gram1007_run8 := by decide +kernel

private def box17503_2_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1007_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_2_gram1007_run16 : Option (Grid 11) := box17503_2_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1007_run16_eq : (box17503_2_gram1007_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_2_gram1007_run16 := by decide +kernel

private theorem box17503_2_gram1007_run : box17503_2_gram1006_left.bind (run row17503Orientation.signs 17 0xa25151a4918354a193a8a9419031a38051a8439851a49184918384a140a1a381a081) = box17503_2_gram1007_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25151a4918354a193a8a9419031a38051a8439851a49184918384a140a1a381a081 box17503_2_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25151a4918354a193a8a9419031a38051a8 box17503_2_gram1007_run8_eq (box17503_2_gram1007_run16_eq))

private def box17503_2_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1007_run16 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram1007_left : Option (Grid 11) := box17503_2_gram1007_leftRows.map Grid.ofRows
private theorem box17503_2_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1007_run16 0 0 8 10 (-1835086027363) false = box17503_2_gram1007_left := by decide +kernel

private def box17503_2_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1007_run16 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram1007_right : Option (Grid 11) := box17503_2_gram1007_rightRows.map Grid.ofRows
private theorem box17503_2_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1007_run16 0 0 8 10 (-1835086027363) true = box17503_2_gram1007_right := by decide +kernel

private def box17503_2_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1007_left.bind (run row17503Orientation.signs 8 0x21a4429342a12130321092a8a285219392433240213093a832a84298a94182a042a0a28582a0a285923182a0))).map Grid.toRows)
private def box17503_2_gram1008_run0 : Option (Grid 11) := box17503_2_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1008_run0_eq : (box17503_2_gram1007_left.bind (run row17503Orientation.signs 8 0x21a4429342a12130321092a8a285219392433240213093a832a84298a94182a042a0a28582a0a285923182a0)) = box17503_2_gram1008_run0 := by decide +kernel

private def box17503_2_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1008_run0.bind (run row17503Orientation.signs 8 0x21a4429342a12130321092a8a285219392433240213093a832a84298))).map Grid.toRows)
private def box17503_2_gram1008_run8 : Option (Grid 11) := box17503_2_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1008_run8_eq : (box17503_2_gram1008_run0.bind (run row17503Orientation.signs 8 0x21a4429342a12130321092a8a285219392433240213093a832a84298)) = box17503_2_gram1008_run8 := by decide +kernel

private def box17503_2_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1008_run8.bind (run row17503Orientation.signs 6 0x21a4429342a12130321092a8))).map Grid.toRows)
private def box17503_2_gram1008_run16 : Option (Grid 11) := box17503_2_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1008_run16_eq : (box17503_2_gram1008_run8.bind (run row17503Orientation.signs 6 0x21a4429342a12130321092a8)) = box17503_2_gram1008_run16 := by decide +kernel

private theorem box17503_2_gram1008_run : box17503_2_gram1007_left.bind (run row17503Orientation.signs 22 0x21a4429342a12130321092a8a285219392433240213093a832a84298a94182a042a0a28582a0a285923182a0) = box17503_2_gram1008_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a4429342a12130321092a8a285219392433240213093a832a84298a94182a042a0a28582a0a285923182a0 box17503_2_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a4429342a12130321092a8a285219392433240213093a832a84298 box17503_2_gram1008_run8_eq (box17503_2_gram1008_run16_eq))

def box17503_2_gram1008 : Tree 11 := .close 22 0x21a4429342a12130321092a8a285219392433240213093a832a84298a94182a042a0a28582a0a285923182a0
private theorem box17503_2_gram1008_checked : box17503_2_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1007_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1008_run (by decide +kernel)

private def box17503_2_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1007_right.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a89184a08484a140a1a981a381a081a380))).map Grid.toRows)
private def box17503_2_gram1009_run0 : Option (Grid 11) := box17503_2_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run0_eq : (box17503_2_gram1007_right.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a89184a08484a140a1a981a381a081a380)) = box17503_2_gram1009_run0 := by decide +kernel

private def box17503_2_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1009_run0.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a8))).map Grid.toRows)
private def box17503_2_gram1009_run8 : Option (Grid 11) := box17503_2_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run8_eq : (box17503_2_gram1009_run0.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a8)) = box17503_2_gram1009_run8 := by decide +kernel

private def box17503_2_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1009_run8.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251))).map Grid.toRows)
private def box17503_2_gram1009_run16 : Option (Grid 11) := box17503_2_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run16_eq : (box17503_2_gram1009_run8.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251)) = box17503_2_gram1009_run16 := by decide +kernel

private def box17503_2_gram1009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1009_run16.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398))).map Grid.toRows)
private def box17503_2_gram1009_run24 : Option (Grid 11) := box17503_2_gram1009_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run24_eq : (box17503_2_gram1009_run16.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398)) = box17503_2_gram1009_run24 := by decide +kernel

private def box17503_2_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1009_run24.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a981))).map Grid.toRows)
private def box17503_2_gram1009_run32 : Option (Grid 11) := box17503_2_gram1009_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run32_eq : (box17503_2_gram1009_run24.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a981)) = box17503_2_gram1009_run32 := by decide +kernel

private def box17503_2_gram1009_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1009_run32.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a8))).map Grid.toRows)
private def box17503_2_gram1009_run40 : Option (Grid 11) := box17503_2_gram1009_run40Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run40_eq : (box17503_2_gram1009_run32.bind (run row17503Orientation.signs 8 0x9076607297627032923132402130321097a8)) = box17503_2_gram1009_run40 := by decide +kernel

private def box17503_2_gram1009_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1009_run40.bind (run row17503Orientation.signs 1 0x9076))).map Grid.toRows)
private def box17503_2_gram1009_run48 : Option (Grid 11) := box17503_2_gram1009_run48Rows.map Grid.ofRows
private theorem box17503_2_gram1009_run48_eq : (box17503_2_gram1009_run40.bind (run row17503Orientation.signs 1 0x9076)) = box17503_2_gram1009_run48 := by decide +kernel

private theorem box17503_2_gram1009_run : box17503_2_gram1007_right.bind (run row17503Orientation.signs 49 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a89184a08484a140a1a981a381a081a380) = box17503_2_gram1009_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a89184a08484a140a1a981a381a081a380 box17503_2_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a8 box17503_2_gram1009_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251 box17503_2_gram1009_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398 box17503_2_gram1009_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a981 box17503_2_gram1009_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x9076607297627032923132402130321097a8 box17503_2_gram1009_run40_eq (box17503_2_gram1009_run48_eq))))))

def box17503_2_gram1009 : Tree 11 := .close 49 0x9076607297627032923132402130321097a890a870a8429821877296978387a1a9814251a9419231403182a0213093a84398328551a49184a08487a3918354a1a251a94184a082a0a38093a853a851a840a89184a08484a140a1a981a381a081a380
private theorem box17503_2_gram1009_checked : box17503_2_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1007_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1009_run (by decide +kernel)

def box17503_2_gram1007 : Tree 11 := .split 17 0xa25151a4918354a193a8a9419031a38051a8439851a49184918384a140a1a381a081 8 10 (-1835086027363) box17503_2_gram1008 box17503_2_gram1009
private theorem box17503_2_gram1007_checked : box17503_2_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1006_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1007_run box17503_2_gram1007_left_eq box17503_2_gram1007_right_eq box17503_2_gram1008_checked box17503_2_gram1009_checked

private def box17503_2_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1006_right.bind (run row17503Orientation.signs 8 0x82a0a251a94151a4918354a151a8439851a4918484a140a1a041))).map Grid.toRows)
private def box17503_2_gram1010_run0 : Option (Grid 11) := box17503_2_gram1010_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1010_run0_eq : (box17503_2_gram1006_right.bind (run row17503Orientation.signs 8 0x82a0a251a94151a4918354a151a8439851a4918484a140a1a041)) = box17503_2_gram1010_run0 := by decide +kernel

private def box17503_2_gram1010_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1010_run0.bind (run row17503Orientation.signs 5 0x82a0a251a94151a49183))).map Grid.toRows)
private def box17503_2_gram1010_run8 : Option (Grid 11) := box17503_2_gram1010_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1010_run8_eq : (box17503_2_gram1010_run0.bind (run row17503Orientation.signs 5 0x82a0a251a94151a49183)) = box17503_2_gram1010_run8 := by decide +kernel

private theorem box17503_2_gram1010_run : box17503_2_gram1006_right.bind (run row17503Orientation.signs 13 0x82a0a251a94151a4918354a151a8439851a4918484a140a1a041) = box17503_2_gram1010_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a0a251a94151a4918354a151a8439851a4918484a140a1a041 box17503_2_gram1010_run0_eq (box17503_2_gram1010_run8_eq)

private def box17503_2_gram1010_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1010_run8 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram1010_left : Option (Grid 11) := box17503_2_gram1010_leftRows.map Grid.ofRows
private theorem box17503_2_gram1010_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1010_run8 0 0 8 10 (-1835086027363) false = box17503_2_gram1010_left := by decide +kernel

private def box17503_2_gram1010_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1010_run8 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram1010_right : Option (Grid 11) := box17503_2_gram1010_rightRows.map Grid.ofRows
private theorem box17503_2_gram1010_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1010_run8 0 0 8 10 (-1835086027363) true = box17503_2_gram1010_right := by decide +kernel

private def box17503_2_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1010_left.bind (run row17503Orientation.signs 8 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285918382a093a853a851a8a285a381a380))).map Grid.toRows)
private def box17503_2_gram1011_run0 : Option (Grid 11) := box17503_2_gram1011_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1011_run0_eq : (box17503_2_gram1010_left.bind (run row17503Orientation.signs 8 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285918382a093a853a851a8a285a381a380)) = box17503_2_gram1011_run0 := by decide +kernel

private def box17503_2_gram1011_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1011_run0.bind (run row17503Orientation.signs 8 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285))).map Grid.toRows)
private def box17503_2_gram1011_run8 : Option (Grid 11) := box17503_2_gram1011_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1011_run8_eq : (box17503_2_gram1011_run0.bind (run row17503Orientation.signs 8 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285)) = box17503_2_gram1011_run8 := by decide +kernel

private def box17503_2_gram1011_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1011_run8.bind (run row17503Orientation.signs 8 0x312021a44293324092a832a84298a28582a093a8))).map Grid.toRows)
private def box17503_2_gram1011_run16 : Option (Grid 11) := box17503_2_gram1011_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1011_run16_eq : (box17503_2_gram1011_run8.bind (run row17503Orientation.signs 8 0x312021a44293324092a832a84298a28582a093a8)) = box17503_2_gram1011_run16 := by decide +kernel

private def box17503_2_gram1011_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1011_run16.bind (run row17503Orientation.signs 2 0x312021a4))).map Grid.toRows)
private def box17503_2_gram1011_run24 : Option (Grid 11) := box17503_2_gram1011_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1011_run24_eq : (box17503_2_gram1011_run16.bind (run row17503Orientation.signs 2 0x312021a4)) = box17503_2_gram1011_run24 := by decide +kernel

private theorem box17503_2_gram1011_run : box17503_2_gram1010_left.bind (run row17503Orientation.signs 26 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285918382a093a853a851a8a285a381a380) = box17503_2_gram1011_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285918382a093a853a851a8a285a381a380 box17503_2_gram1011_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285 box17503_2_gram1011_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312021a44293324092a832a84298a28582a093a8 box17503_2_gram1011_run16_eq (box17503_2_gram1011_run24_eq)))

def box17503_2_gram1011 : Tree 11 := .close 26 0x312021a44293324092a832a84298a28582a093a8a2859285954354a14251a94182a0a285918382a093a853a851a8a285a381a380
private theorem box17503_2_gram1011_checked : box17503_2_gram1011.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1010_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1011_run (by decide +kernel)

private def box17503_2_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1010_right.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a38093a853a851a84398918484a1a381a081))).map Grid.toRows)
private def box17503_2_gram1012_run0 : Option (Grid 11) := box17503_2_gram1012_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1012_run0_eq : (box17503_2_gram1010_right.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a38093a853a851a84398918484a1a381a081)) = box17503_2_gram1012_run0 := by decide +kernel

private def box17503_2_gram1012_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1012_run0.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a380))).map Grid.toRows)
private def box17503_2_gram1012_run8 : Option (Grid 11) := box17503_2_gram1012_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1012_run8_eq : (box17503_2_gram1012_run0.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a380)) = box17503_2_gram1012_run8 := by decide +kernel

private def box17503_2_gram1012_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1012_run8.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a941))).map Grid.toRows)
private def box17503_2_gram1012_run16 : Option (Grid 11) := box17503_2_gram1012_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1012_run16_eq : (box17503_2_gram1012_run8.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a941)) = box17503_2_gram1012_run16 := by decide +kernel

private def box17503_2_gram1012_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1012_run16.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183))).map Grid.toRows)
private def box17503_2_gram1012_run24 : Option (Grid 11) := box17503_2_gram1012_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1012_run24_eq : (box17503_2_gram1012_run16.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183)) = box17503_2_gram1012_run24 := by decide +kernel

private def box17503_2_gram1012_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1012_run24.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240))).map Grid.toRows)
private def box17503_2_gram1012_run32 : Option (Grid 11) := box17503_2_gram1012_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1012_run32_eq : (box17503_2_gram1012_run24.bind (run row17503Orientation.signs 8 0x4093439290626032425192312130321021933240)) = box17503_2_gram1012_run32 := by decide +kernel

private def box17503_2_gram1012_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1012_run32.bind (run row17503Orientation.signs 2 0x40934392))).map Grid.toRows)
private def box17503_2_gram1012_run40 : Option (Grid 11) := box17503_2_gram1012_run40Rows.map Grid.ofRows
private theorem box17503_2_gram1012_run40_eq : (box17503_2_gram1012_run32.bind (run row17503Orientation.signs 2 0x40934392)) = box17503_2_gram1012_run40 := by decide +kernel

private theorem box17503_2_gram1012_run : box17503_2_gram1010_right.bind (run row17503Orientation.signs 42 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a38093a853a851a84398918484a1a381a081) = box17503_2_gram1012_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a38093a853a851a84398918484a1a381a081 box17503_2_gram1012_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a380 box17503_2_gram1012_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a941 box17503_2_gram1012_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183 box17503_2_gram1012_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x4093439290626032425192312130321021933240 box17503_2_gram1012_run32_eq (box17503_2_gram1012_run40_eq)))))

def box17503_2_gram1012 : Tree 11 := .close 42 0x4093439290626032425192312130321021933240213093a842983285a941923182a09183a2514251213093a8328551a454a1a94182a051a4918354a1a25190314031a38093a853a851a84398918484a1a381a081
private theorem box17503_2_gram1012_checked : box17503_2_gram1012.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1010_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1012_run (by decide +kernel)

def box17503_2_gram1010 : Tree 11 := .split 13 0x82a0a251a94151a4918354a151a8439851a4918484a140a1a041 8 10 (-1835086027363) box17503_2_gram1011 box17503_2_gram1012
private theorem box17503_2_gram1010_checked : box17503_2_gram1010.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1006_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1010_run box17503_2_gram1010_left_eq box17503_2_gram1010_right_eq box17503_2_gram1011_checked box17503_2_gram1012_checked

def box17503_2_gram1006 : Tree 11 := .split 4 0x93814381a0818031 1 10 (156772880508141) box17503_2_gram1007 box17503_2_gram1010
private theorem box17503_2_gram1006_checked : box17503_2_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1005_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1006_run box17503_2_gram1006_left_eq box17503_2_gram1006_right_eq box17503_2_gram1007_checked box17503_2_gram1010_checked

private def box17503_2_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1005_right.bind (run row17503Orientation.signs 4 0x9031938191838031))).map Grid.toRows)
private def box17503_2_gram1013_run0 : Option (Grid 11) := box17503_2_gram1013_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1013_run0_eq : (box17503_2_gram1005_right.bind (run row17503Orientation.signs 4 0x9031938191838031)) = box17503_2_gram1013_run0 := by decide +kernel

private theorem box17503_2_gram1013_run : box17503_2_gram1005_right.bind (run row17503Orientation.signs 4 0x9031938191838031) = box17503_2_gram1013_run0 :=
  box17503_2_gram1013_run0_eq

private def box17503_2_gram1013_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1013_run0 0 0 1 10 (156772880508141) false).map Grid.toRows)
private def box17503_2_gram1013_left : Option (Grid 11) := box17503_2_gram1013_leftRows.map Grid.ofRows
private theorem box17503_2_gram1013_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1013_run0 0 0 1 10 (156772880508141) false = box17503_2_gram1013_left := by decide +kernel

private def box17503_2_gram1013_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1013_run0 0 0 1 10 (156772880508141) true).map Grid.toRows)
private def box17503_2_gram1013_right : Option (Grid 11) := box17503_2_gram1013_rightRows.map Grid.ofRows
private theorem box17503_2_gram1013_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1013_run0 0 0 1 10 (156772880508141) true = box17503_2_gram1013_right := by decide +kernel

private def box17503_2_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1013_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a454a1a94151a49184918384a154a1a371))).map Grid.toRows)
private def box17503_2_gram1014_run0 : Option (Grid 11) := box17503_2_gram1014_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1014_run0_eq : (box17503_2_gram1013_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a454a1a94151a49184918384a154a1a371)) = box17503_2_gram1014_run0 := by decide +kernel

private def box17503_2_gram1014_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1014_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a4))).map Grid.toRows)
private def box17503_2_gram1014_run8 : Option (Grid 11) := box17503_2_gram1014_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1014_run8_eq : (box17503_2_gram1014_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a4)) = box17503_2_gram1014_run8 := by decide +kernel

private def box17503_2_gram1014_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1014_run8.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a94191a8))).map Grid.toRows)
private def box17503_2_gram1014_run16 : Option (Grid 11) := box17503_2_gram1014_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1014_run16_eq : (box17503_2_gram1014_run8.bind (run row17503Orientation.signs 8 0x93a891a8a94191a89183a94193a891a8a94191a8)) = box17503_2_gram1014_run16 := by decide +kernel

private def box17503_2_gram1014_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1014_run16.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_2_gram1014_run24 : Option (Grid 11) := box17503_2_gram1014_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1014_run24_eq : (box17503_2_gram1014_run16.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_2_gram1014_run24 := by decide +kernel

private theorem box17503_2_gram1014_run : box17503_2_gram1013_left.bind (run row17503Orientation.signs 26 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a454a1a94151a49184918384a154a1a371) = box17503_2_gram1014_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a454a1a94151a49184918384a154a1a371 box17503_2_gram1014_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a4 box17503_2_gram1014_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a8a94191a89183a94193a891a8a94191a8 box17503_2_gram1014_run16_eq (box17503_2_gram1014_run24_eq)))

private def box17503_2_gram1014_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1014_run24 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram1014_left : Option (Grid 11) := box17503_2_gram1014_leftRows.map Grid.ofRows
private theorem box17503_2_gram1014_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1014_run24 0 0 8 10 (-1835086027363) false = box17503_2_gram1014_left := by decide +kernel

private def box17503_2_gram1014_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1014_run24 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram1014_right : Option (Grid 11) := box17503_2_gram1014_rightRows.map Grid.ofRows
private theorem box17503_2_gram1014_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1014_run24 0 0 8 10 (-1835086027363) true = box17503_2_gram1014_right := by decide +kernel

private def box17503_2_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1014_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251a94193a891a851a8a2859183a381a941))).map Grid.toRows)
private def box17503_2_gram1015_run0 : Option (Grid 11) := box17503_2_gram1015_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run0_eq : (box17503_2_gram1014_left.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251a94193a891a851a8a2859183a381a941)) = box17503_2_gram1015_run0 := by decide +kernel

private def box17503_2_gram1015_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251))).map Grid.toRows)
private def box17503_2_gram1015_run8 : Option (Grid 11) := box17503_2_gram1015_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run8_eq : (box17503_2_gram1015_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251)) = box17503_2_gram1015_run8 := by decide +kernel

private def box17503_2_gram1015_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1))).map Grid.toRows)
private def box17503_2_gram1015_run16 : Option (Grid 11) := box17503_2_gram1015_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run16_eq : (box17503_2_gram1015_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1)) = box17503_2_gram1015_run16 := by decide +kernel

private def box17503_2_gram1015_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a49183))).map Grid.toRows)
private def box17503_2_gram1015_run24 : Option (Grid 11) := box17503_2_gram1015_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run24_eq : (box17503_2_gram1015_run16.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a49183)) = box17503_2_gram1015_run24 := by decide +kernel

private def box17503_2_gram1015_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_run24.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_2_gram1015_run32 : Option (Grid 11) := box17503_2_gram1015_run32Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run32_eq : (box17503_2_gram1015_run24.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8)) = box17503_2_gram1015_run32 := by decide +kernel

private def box17503_2_gram1015_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_run32.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8))).map Grid.toRows)
private def box17503_2_gram1015_run40 : Option (Grid 11) := box17503_2_gram1015_run40Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run40_eq : (box17503_2_gram1015_run32.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8)) = box17503_2_gram1015_run40 := by decide +kernel

private def box17503_2_gram1015_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_run40.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_2_gram1015_run48 : Option (Grid 11) := box17503_2_gram1015_run48Rows.map Grid.ofRows
private theorem box17503_2_gram1015_run48_eq : (box17503_2_gram1015_run40.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_2_gram1015_run48 := by decide +kernel

private theorem box17503_2_gram1015_run : box17503_2_gram1014_left.bind (run row17503Orientation.signs 49 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251a94193a891a851a8a2859183a381a941) = box17503_2_gram1015_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251a94193a891a851a8a2859183a381a941 box17503_2_gram1015_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251 box17503_2_gram1015_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1 box17503_2_gram1015_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a49183 box17503_2_gram1015_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a8 box17503_2_gram1015_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x91a89183a94193a891a89183a94193a891a8 box17503_2_gram1015_run40_eq (box17503_2_gram1015_run48_eq))))))

private def box17503_2_gram1015_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1015_run48 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram1015_left : Option (Grid 11) := box17503_2_gram1015_leftRows.map Grid.ofRows
private theorem box17503_2_gram1015_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1015_run48 0 0 1 8 (183019345433864) false = box17503_2_gram1015_left := by decide +kernel

private def box17503_2_gram1015_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1015_run48 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram1015_right : Option (Grid 11) := box17503_2_gram1015_rightRows.map Grid.ofRows
private theorem box17503_2_gram1015_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1015_run48 0 0 1 8 (183019345433864) true = box17503_2_gram1015_right := by decide +kernel

private def box17503_2_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_left.bind (run row17503Orientation.signs 8 0xa140a0984098849390529251a9419541403193a892a891a850a8439884a1a981a3814381a0815081a9418031))).map Grid.toRows)
private def box17503_2_gram1016_run0 : Option (Grid 11) := box17503_2_gram1016_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1016_run0_eq : (box17503_2_gram1015_left.bind (run row17503Orientation.signs 8 0xa140a0984098849390529251a9419541403193a892a891a850a8439884a1a981a3814381a0815081a9418031)) = box17503_2_gram1016_run0 := by decide +kernel

private def box17503_2_gram1016_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1016_run0.bind (run row17503Orientation.signs 8 0xa140a0984098849390529251a9419541403193a892a891a850a84398))).map Grid.toRows)
private def box17503_2_gram1016_run8 : Option (Grid 11) := box17503_2_gram1016_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1016_run8_eq : (box17503_2_gram1016_run0.bind (run row17503Orientation.signs 8 0xa140a0984098849390529251a9419541403193a892a891a850a84398)) = box17503_2_gram1016_run8 := by decide +kernel

private def box17503_2_gram1016_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1016_run8.bind (run row17503Orientation.signs 6 0xa140a0984098849390529251))).map Grid.toRows)
private def box17503_2_gram1016_run16 : Option (Grid 11) := box17503_2_gram1016_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1016_run16_eq : (box17503_2_gram1016_run8.bind (run row17503Orientation.signs 6 0xa140a0984098849390529251)) = box17503_2_gram1016_run16 := by decide +kernel

private theorem box17503_2_gram1016_run : box17503_2_gram1015_left.bind (run row17503Orientation.signs 22 0xa140a0984098849390529251a9419541403193a892a891a850a8439884a1a981a3814381a0815081a9418031) = box17503_2_gram1016_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa140a0984098849390529251a9419541403193a892a891a850a8439884a1a981a3814381a0815081a9418031 box17503_2_gram1016_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa140a0984098849390529251a9419541403193a892a891a850a84398 box17503_2_gram1016_run8_eq (box17503_2_gram1016_run16_eq))

def box17503_2_gram1016 : Tree 11 := .close 22 0xa140a0984098849390529251a9419541403193a892a891a850a8439884a1a981a3814381a0815081a9418031
private theorem box17503_2_gram1016_checked : box17503_2_gram1016.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1015_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1016_run (by decide +kernel)

private def box17503_2_gram1017_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1015_right.bind (run row17503Orientation.signs 8 0x80948493409390529541403193a890a850a84398918384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_2_gram1017_run0 : Option (Grid 11) := box17503_2_gram1017_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1017_run0_eq : (box17503_2_gram1015_right.bind (run row17503Orientation.signs 8 0x80948493409390529541403193a890a850a84398918384a1a3814381a08150818031)) = box17503_2_gram1017_run0 := by decide +kernel

private def box17503_2_gram1017_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1017_run0.bind (run row17503Orientation.signs 8 0x80948493409390529541403193a890a850a8))).map Grid.toRows)
private def box17503_2_gram1017_run8 : Option (Grid 11) := box17503_2_gram1017_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1017_run8_eq : (box17503_2_gram1017_run0.bind (run row17503Orientation.signs 8 0x80948493409390529541403193a890a850a8)) = box17503_2_gram1017_run8 := by decide +kernel

private def box17503_2_gram1017_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1017_run8.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_2_gram1017_run16 : Option (Grid 11) := box17503_2_gram1017_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1017_run16_eq : (box17503_2_gram1017_run8.bind (run row17503Orientation.signs 1 0x8094)) = box17503_2_gram1017_run16 := by decide +kernel

private theorem box17503_2_gram1017_run : box17503_2_gram1015_right.bind (run row17503Orientation.signs 17 0x80948493409390529541403193a890a850a84398918384a1a3814381a08150818031) = box17503_2_gram1017_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x80948493409390529541403193a890a850a84398918384a1a3814381a08150818031 box17503_2_gram1017_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x80948493409390529541403193a890a850a8 box17503_2_gram1017_run8_eq (box17503_2_gram1017_run16_eq))

def box17503_2_gram1017 : Tree 11 := .close 17 0x80948493409390529541403193a890a850a84398918384a1a3814381a08150818031
private theorem box17503_2_gram1017_checked : box17503_2_gram1017.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1015_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1017_run (by decide +kernel)

def box17503_2_gram1015 : Tree 11 := .split 49 0x91a89183a94193a891a89183a94193a891a89183a94193a891a89183a94193a891a89183a251a94193a891a882a551a4918354a1a251a94193a891a8928551a454a1a941954191a882a551a4918354a1a251a94193a891a851a8a2859183a381a941 1 8 (183019345433864) box17503_2_gram1016 box17503_2_gram1017
private theorem box17503_2_gram1015_checked : box17503_2_gram1015.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1014_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1015_run box17503_2_gram1015_left_eq box17503_2_gram1015_right_eq box17503_2_gram1016_checked box17503_2_gram1017_checked

private def box17503_2_gram1018_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1014_right.bind (run row17503Orientation.signs 8 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251a94195a893a853a891a851a8a285a081))).map Grid.toRows)
private def box17503_2_gram1018_run0 : Option (Grid 11) := box17503_2_gram1018_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1018_run0_eq : (box17503_2_gram1014_right.bind (run row17503Orientation.signs 8 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251a94195a893a853a891a851a8a285a081)) = box17503_2_gram1018_run0 := by decide +kernel

private def box17503_2_gram1018_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1018_run0.bind (run row17503Orientation.signs 8 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251))).map Grid.toRows)
private def box17503_2_gram1018_run8 : Option (Grid 11) := box17503_2_gram1018_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1018_run8_eq : (box17503_2_gram1018_run0.bind (run row17503Orientation.signs 8 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251)) = box17503_2_gram1018_run8 := by decide +kernel

private def box17503_2_gram1018_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1018_run8.bind (run row17503Orientation.signs 8 0x9251952192a021a0958091a8a098509290525081a2519251a9419541))).map Grid.toRows)
private def box17503_2_gram1018_run16 : Option (Grid 11) := box17503_2_gram1018_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1018_run16_eq : (box17503_2_gram1018_run8.bind (run row17503Orientation.signs 8 0x9251952192a021a0958091a8a098509290525081a2519251a9419541)) = box17503_2_gram1018_run16 := by decide +kernel

private def box17503_2_gram1018_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1018_run16.bind (run row17503Orientation.signs 6 0x9251952192a021a0958091a8))).map Grid.toRows)
private def box17503_2_gram1018_run24 : Option (Grid 11) := box17503_2_gram1018_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1018_run24_eq : (box17503_2_gram1018_run16.bind (run row17503Orientation.signs 6 0x9251952192a021a0958091a8)) = box17503_2_gram1018_run24 := by decide +kernel

private theorem box17503_2_gram1018_run : box17503_2_gram1014_right.bind (run row17503Orientation.signs 30 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251a94195a893a853a891a851a8a285a081) = box17503_2_gram1018_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251a94195a893a853a891a851a8a285a081 box17503_2_gram1018_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251 box17503_2_gram1018_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x9251952192a021a0958091a8a098509290525081a2519251a9419541 box17503_2_gram1018_run16_eq (box17503_2_gram1018_run24_eq)))

def box17503_2_gram1018 : Tree 11 := .close 30 0x9251952192a021a0958091a8a098509290525081a2519251a9419541503191a890a851a4918354a192a1a251a94195a893a853a891a851a8a285a081
private theorem box17503_2_gram1018_checked : box17503_2_gram1018.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1014_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1018_run (by decide +kernel)

def box17503_2_gram1014 : Tree 11 := .split 26 0x93a891a8a94191a89183a94193a891a8a94191a89183a94193a891a8a941918393a851a454a1a94151a49184918384a154a1a371 8 10 (-1835086027363) box17503_2_gram1015 box17503_2_gram1018
private theorem box17503_2_gram1014_checked : box17503_2_gram1014.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1013_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1014_run box17503_2_gram1014_left_eq box17503_2_gram1014_right_eq box17503_2_gram1015_checked box17503_2_gram1018_checked

private def box17503_2_gram1019_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1013_right.bind (run row17503Orientation.signs 8 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a193a851a891a451a484a154a1a371a941))).map Grid.toRows)
private def box17503_2_gram1019_run0 : Option (Grid 11) := box17503_2_gram1019_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1019_run0_eq : (box17503_2_gram1013_right.bind (run row17503Orientation.signs 8 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a193a851a891a451a484a154a1a371a941)) = box17503_2_gram1019_run0 := by decide +kernel

private def box17503_2_gram1019_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1019_run0.bind (run row17503Orientation.signs 8 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a1))).map Grid.toRows)
private def box17503_2_gram1019_run8 : Option (Grid 11) := box17503_2_gram1019_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1019_run8_eq : (box17503_2_gram1019_run0.bind (run row17503Orientation.signs 8 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a1)) = box17503_2_gram1019_run8 := by decide +kernel

private def box17503_2_gram1019_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1019_run8.bind (run row17503Orientation.signs 8 0x93a882a591a451a4918354a15081a251a941))).map Grid.toRows)
private def box17503_2_gram1019_run16 : Option (Grid 11) := box17503_2_gram1019_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1019_run16_eq : (box17503_2_gram1019_run8.bind (run row17503Orientation.signs 8 0x93a882a591a451a4918354a15081a251a941)) = box17503_2_gram1019_run16 := by decide +kernel

private def box17503_2_gram1019_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1019_run16.bind (run row17503Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box17503_2_gram1019_run24 : Option (Grid 11) := box17503_2_gram1019_run24Rows.map Grid.ofRows
private theorem box17503_2_gram1019_run24_eq : (box17503_2_gram1019_run16.bind (run row17503Orientation.signs 1 0x93a8)) = box17503_2_gram1019_run24 := by decide +kernel

private theorem box17503_2_gram1019_run : box17503_2_gram1013_right.bind (run row17503Orientation.signs 25 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a193a851a891a451a484a154a1a371a941) = box17503_2_gram1019_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a193a851a891a451a484a154a1a371a941 box17503_2_gram1019_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a1 box17503_2_gram1019_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x93a882a591a451a4918354a15081a251a941 box17503_2_gram1019_run16_eq (box17503_2_gram1019_run24_eq)))

private def box17503_2_gram1019_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1019_run24 0 0 8 10 (-1835086027363) false).map Grid.toRows)
private def box17503_2_gram1019_left : Option (Grid 11) := box17503_2_gram1019_leftRows.map Grid.ofRows
private theorem box17503_2_gram1019_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1019_run24 0 0 8 10 (-1835086027363) false = box17503_2_gram1019_left := by decide +kernel

private def box17503_2_gram1019_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1019_run24 0 0 8 10 (-1835086027363) true).map Grid.toRows)
private def box17503_2_gram1019_right : Option (Grid 11) := box17503_2_gram1019_rightRows.map Grid.ofRows
private theorem box17503_2_gram1019_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1019_run24 0 0 8 10 (-1835086027363) true = box17503_2_gram1019_right := by decide +kernel

private def box17503_2_gram1020_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1019_left.bind (run row17503Orientation.signs 8 0x503182a5928551a4918354a1a251954193a853a851a8))).map Grid.toRows)
private def box17503_2_gram1020_run0 : Option (Grid 11) := box17503_2_gram1020_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1020_run0_eq : (box17503_2_gram1019_left.bind (run row17503Orientation.signs 8 0x503182a5928551a4918354a1a251954193a853a851a8)) = box17503_2_gram1020_run0 := by decide +kernel

private def box17503_2_gram1020_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1020_run0.bind (run row17503Orientation.signs 3 0x503182a59285))).map Grid.toRows)
private def box17503_2_gram1020_run8 : Option (Grid 11) := box17503_2_gram1020_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1020_run8_eq : (box17503_2_gram1020_run0.bind (run row17503Orientation.signs 3 0x503182a59285)) = box17503_2_gram1020_run8 := by decide +kernel

private theorem box17503_2_gram1020_run : box17503_2_gram1019_left.bind (run row17503Orientation.signs 11 0x503182a5928551a4918354a1a251954193a853a851a8) = box17503_2_gram1020_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x503182a5928551a4918354a1a251954193a853a851a8 box17503_2_gram1020_run0_eq (box17503_2_gram1020_run8_eq)

private def box17503_2_gram1020_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1020_run8 0 0 1 8 (183019345433864) false).map Grid.toRows)
private def box17503_2_gram1020_left : Option (Grid 11) := box17503_2_gram1020_leftRows.map Grid.ofRows
private theorem box17503_2_gram1020_left_eq : splitChild? row17503Orientation.signs box17503_2_gram1020_run8 0 0 1 8 (183019345433864) false = box17503_2_gram1020_left := by decide +kernel

private def box17503_2_gram1020_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_2_gram1020_run8 0 0 1 8 (183019345433864) true).map Grid.toRows)
private def box17503_2_gram1020_right : Option (Grid 11) := box17503_2_gram1020_rightRows.map Grid.ofRows
private theorem box17503_2_gram1020_right_eq : splitChild? row17503Orientation.signs box17503_2_gram1020_run8 0 0 1 8 (183019345433864) true = box17503_2_gram1020_right := by decide +kernel

private def box17503_2_gram1021_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1020_left.bind (run row17503Orientation.signs 8 0x9052954192a0918092a891a890a850a8a098a293a9439052a3814381a081508195418031))).map Grid.toRows)
private def box17503_2_gram1021_run0 : Option (Grid 11) := box17503_2_gram1021_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1021_run0_eq : (box17503_2_gram1020_left.bind (run row17503Orientation.signs 8 0x9052954192a0918092a891a890a850a8a098a293a9439052a3814381a081508195418031)) = box17503_2_gram1021_run0 := by decide +kernel

private def box17503_2_gram1021_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1021_run0.bind (run row17503Orientation.signs 8 0x9052954192a0918092a891a890a850a8a098a293))).map Grid.toRows)
private def box17503_2_gram1021_run8 : Option (Grid 11) := box17503_2_gram1021_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1021_run8_eq : (box17503_2_gram1021_run0.bind (run row17503Orientation.signs 8 0x9052954192a0918092a891a890a850a8a098a293)) = box17503_2_gram1021_run8 := by decide +kernel

private def box17503_2_gram1021_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1021_run8.bind (run row17503Orientation.signs 2 0x90529541))).map Grid.toRows)
private def box17503_2_gram1021_run16 : Option (Grid 11) := box17503_2_gram1021_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1021_run16_eq : (box17503_2_gram1021_run8.bind (run row17503Orientation.signs 2 0x90529541)) = box17503_2_gram1021_run16 := by decide +kernel

private theorem box17503_2_gram1021_run : box17503_2_gram1020_left.bind (run row17503Orientation.signs 18 0x9052954192a0918092a891a890a850a8a098a293a9439052a3814381a081508195418031) = box17503_2_gram1021_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9052954192a0918092a891a890a850a8a098a293a9439052a3814381a081508195418031 box17503_2_gram1021_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9052954192a0918092a891a890a850a8a098a293 box17503_2_gram1021_run8_eq (box17503_2_gram1021_run16_eq))

def box17503_2_gram1021 : Tree 11 := .close 18 0x9052954192a0918092a891a890a850a8a098a293a9439052a3814381a081508195418031
private theorem box17503_2_gram1021_checked : box17503_2_gram1021.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1020_left = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1021_run (by decide +kernel)

private def box17503_2_gram1022_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1020_right.bind (run row17503Orientation.signs 8 0x90529251954150319180215051a890a892859183a94395439052a38153814381a081508195418031))).map Grid.toRows)
private def box17503_2_gram1022_run0 : Option (Grid 11) := box17503_2_gram1022_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1022_run0_eq : (box17503_2_gram1020_right.bind (run row17503Orientation.signs 8 0x90529251954150319180215051a890a892859183a94395439052a38153814381a081508195418031)) = box17503_2_gram1022_run0 := by decide +kernel

private def box17503_2_gram1022_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1022_run0.bind (run row17503Orientation.signs 8 0x90529251954150319180215051a890a892859183a9439543))).map Grid.toRows)
private def box17503_2_gram1022_run8 : Option (Grid 11) := box17503_2_gram1022_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1022_run8_eq : (box17503_2_gram1022_run0.bind (run row17503Orientation.signs 8 0x90529251954150319180215051a890a892859183a9439543)) = box17503_2_gram1022_run8 := by decide +kernel

private def box17503_2_gram1022_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1022_run8.bind (run row17503Orientation.signs 4 0x9052925195415031))).map Grid.toRows)
private def box17503_2_gram1022_run16 : Option (Grid 11) := box17503_2_gram1022_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1022_run16_eq : (box17503_2_gram1022_run8.bind (run row17503Orientation.signs 4 0x9052925195415031)) = box17503_2_gram1022_run16 := by decide +kernel

private theorem box17503_2_gram1022_run : box17503_2_gram1020_right.bind (run row17503Orientation.signs 20 0x90529251954150319180215051a890a892859183a94395439052a38153814381a081508195418031) = box17503_2_gram1022_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90529251954150319180215051a890a892859183a94395439052a38153814381a081508195418031 box17503_2_gram1022_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90529251954150319180215051a890a892859183a9439543 box17503_2_gram1022_run8_eq (box17503_2_gram1022_run16_eq))

def box17503_2_gram1022 : Tree 11 := .close 20 0x90529251954150319180215051a890a892859183a94395439052a38153814381a081508195418031
private theorem box17503_2_gram1022_checked : box17503_2_gram1022.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1020_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1022_run (by decide +kernel)

def box17503_2_gram1020 : Tree 11 := .split 11 0x503182a5928551a4918354a1a251954193a853a851a8 1 8 (183019345433864) box17503_2_gram1021 box17503_2_gram1022
private theorem box17503_2_gram1020_checked : box17503_2_gram1020.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1019_left = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1020_run box17503_2_gram1020_left_eq box17503_2_gram1020_right_eq box17503_2_gram1021_checked box17503_2_gram1022_checked

private def box17503_2_gram1023_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1019_right.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541))).map Grid.toRows)
private def box17503_2_gram1023_run0 : Option (Grid 11) := box17503_2_gram1023_run0Rows.map Grid.ofRows
private theorem box17503_2_gram1023_run0_eq : (box17503_2_gram1019_right.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541)) = box17503_2_gram1023_run0 := by decide +kernel

private def box17503_2_gram1023_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1023_run0.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a8))).map Grid.toRows)
private def box17503_2_gram1023_run8 : Option (Grid 11) := box17503_2_gram1023_run8Rows.map Grid.ofRows
private theorem box17503_2_gram1023_run8_eq : (box17503_2_gram1023_run0.bind (run row17503Orientation.signs 8 0x8490409884a5905254a140519541503195a8)) = box17503_2_gram1023_run8 := by decide +kernel

private def box17503_2_gram1023_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_2_gram1023_run8.bind (run row17503Orientation.signs 1 0x8490))).map Grid.toRows)
private def box17503_2_gram1023_run16 : Option (Grid 11) := box17503_2_gram1023_run16Rows.map Grid.ofRows
private theorem box17503_2_gram1023_run16_eq : (box17503_2_gram1023_run8.bind (run row17503Orientation.signs 1 0x8490)) = box17503_2_gram1023_run16 := by decide +kernel

private theorem box17503_2_gram1023_run : box17503_2_gram1019_right.bind (run row17503Orientation.signs 17 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541) = box17503_2_gram1023_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541 box17503_2_gram1023_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x8490409884a5905254a140519541503195a8 box17503_2_gram1023_run8_eq (box17503_2_gram1023_run16_eq))

def box17503_2_gram1023 : Tree 11 := .close 17 0x8490409884a5905254a140519541503195a853a891a851a890a892859183a9419541
private theorem box17503_2_gram1023_checked : box17503_2_gram1023.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1019_right = true :=
  Tree.checkToFrom_close_eq box17503_2_gram1023_run (by decide +kernel)

def box17503_2_gram1019 : Tree 11 := .split 25 0x93a882a591a451a4918354a15081a251a94193a891a451a454a1a94151a4918354a193a851a891a451a484a154a1a371a941 8 10 (-1835086027363) box17503_2_gram1020 box17503_2_gram1023
private theorem box17503_2_gram1019_checked : box17503_2_gram1019.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1013_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1019_run box17503_2_gram1019_left_eq box17503_2_gram1019_right_eq box17503_2_gram1020_checked box17503_2_gram1023_checked

def box17503_2_gram1013 : Tree 11 := .split 4 0x9031938191838031 1 10 (156772880508141) box17503_2_gram1014 box17503_2_gram1019
private theorem box17503_2_gram1013_checked : box17503_2_gram1013.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram1005_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1013_run box17503_2_gram1013_left_eq box17503_2_gram1013_right_eq box17503_2_gram1014_checked box17503_2_gram1019_checked

def box17503_2_gram1005 : Tree 11 := .split 5 0x84a554a151a451a8a083 1 8 (170531361739392) box17503_2_gram1006 box17503_2_gram1013
theorem box17503_2_gram1005_checked : box17503_2_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_2_gram979_right = true :=
  Tree.checkToFrom_split_eq box17503_2_gram1005_run box17503_2_gram1005_left_eq box17503_2_gram1005_right_eq box17503_2_gram1006_checked box17503_2_gram1013_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
