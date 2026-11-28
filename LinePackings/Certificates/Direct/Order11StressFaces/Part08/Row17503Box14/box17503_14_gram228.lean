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
private def box17503_14_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram212_right.bind (run row17503Orientation.signs 2 0xa28582a5))).map Grid.toRows)
private def box17503_14_gram228_run0 : Option (Grid 11) := box17503_14_gram228_run0Rows.map Grid.ofRows
private theorem box17503_14_gram228_run0_eq : (box17503_14_gram212_right.bind (run row17503Orientation.signs 2 0xa28582a5)) = box17503_14_gram228_run0 := by decide +kernel

private theorem box17503_14_gram228_run : box17503_14_gram212_right.bind (run row17503Orientation.signs 2 0xa28582a5) = box17503_14_gram228_run0 :=
  box17503_14_gram228_run0_eq

private def box17503_14_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram228_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram228_left : Option (Grid 11) := box17503_14_gram228_leftRows.map Grid.ofRows
private theorem box17503_14_gram228_left_eq : splitChild? row17503Orientation.signs box17503_14_gram228_run0 0 0 1 8 (128795131357800) false = box17503_14_gram228_left := by decide +kernel

private def box17503_14_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram228_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram228_right : Option (Grid 11) := box17503_14_gram228_rightRows.map Grid.ofRows
private theorem box17503_14_gram228_right_eq : splitChild? row17503Orientation.signs box17503_14_gram228_run0 0 0 1 8 (128795131357800) true = box17503_14_gram228_right := by decide +kernel

private def box17503_14_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram228_left.bind (run row17503Orientation.signs 4 0xa041904140818031))).map Grid.toRows)
private def box17503_14_gram229_run0 : Option (Grid 11) := box17503_14_gram229_run0Rows.map Grid.ofRows
private theorem box17503_14_gram229_run0_eq : (box17503_14_gram228_left.bind (run row17503Orientation.signs 4 0xa041904140818031)) = box17503_14_gram229_run0 := by decide +kernel

private theorem box17503_14_gram229_run : box17503_14_gram228_left.bind (run row17503Orientation.signs 4 0xa041904140818031) = box17503_14_gram229_run0 :=
  box17503_14_gram229_run0_eq

private def box17503_14_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram229_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram229_left : Option (Grid 11) := box17503_14_gram229_leftRows.map Grid.ofRows
private theorem box17503_14_gram229_left_eq : splitChild? row17503Orientation.signs box17503_14_gram229_run0 0 0 1 10 (89710961707705) false = box17503_14_gram229_left := by decide +kernel

private def box17503_14_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram229_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram229_right : Option (Grid 11) := box17503_14_gram229_rightRows.map Grid.ofRows
private theorem box17503_14_gram229_right_eq : splitChild? row17503Orientation.signs box17503_14_gram229_run0 0 0 1 10 (89710961707705) true = box17503_14_gram229_right := by decide +kernel

private def box17503_14_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram229_left.bind (run row17503Orientation.signs 7 0x518353a8a310918484a1a081a371))).map Grid.toRows)
private def box17503_14_gram230_run0 : Option (Grid 11) := box17503_14_gram230_run0Rows.map Grid.ofRows
private theorem box17503_14_gram230_run0_eq : (box17503_14_gram229_left.bind (run row17503Orientation.signs 7 0x518353a8a310918484a1a081a371)) = box17503_14_gram230_run0 := by decide +kernel

private theorem box17503_14_gram230_run : box17503_14_gram229_left.bind (run row17503Orientation.signs 7 0x518353a8a310918484a1a081a371) = box17503_14_gram230_run0 :=
  box17503_14_gram230_run0_eq

private def box17503_14_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram230_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram230_left : Option (Grid 11) := box17503_14_gram230_leftRows.map Grid.ofRows
private theorem box17503_14_gram230_left_eq : splitChild? row17503Orientation.signs box17503_14_gram230_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram230_left := by decide +kernel

private def box17503_14_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram230_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram230_right : Option (Grid 11) := box17503_14_gram230_rightRows.map Grid.ofRows
private theorem box17503_14_gram230_right_eq : splitChild? row17503Orientation.signs box17503_14_gram230_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram230_right := by decide +kernel

private def box17503_14_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram230_left.bind (run row17503Orientation.signs 8 0x64a9a98082a597a19081a251a98095a875a851a89184908490a1a08184a0a980))).map Grid.toRows)
private def box17503_14_gram231_run0 : Option (Grid 11) := box17503_14_gram231_run0Rows.map Grid.ofRows
private theorem box17503_14_gram231_run0_eq : (box17503_14_gram230_left.bind (run row17503Orientation.signs 8 0x64a9a98082a597a19081a251a98095a875a851a89184908490a1a08184a0a980)) = box17503_14_gram231_run0 := by decide +kernel

private def box17503_14_gram231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram231_run0.bind (run row17503Orientation.signs 8 0x64a9a98082a597a19081a251a98095a8))).map Grid.toRows)
private def box17503_14_gram231_run8 : Option (Grid 11) := box17503_14_gram231_run8Rows.map Grid.ofRows
private theorem box17503_14_gram231_run8_eq : (box17503_14_gram231_run0.bind (run row17503Orientation.signs 8 0x64a9a98082a597a19081a251a98095a8)) = box17503_14_gram231_run8 := by decide +kernel

private theorem box17503_14_gram231_run : box17503_14_gram230_left.bind (run row17503Orientation.signs 16 0x64a9a98082a597a19081a251a98095a875a851a89184908490a1a08184a0a980) = box17503_14_gram231_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x64a9a98082a597a19081a251a98095a875a851a89184908490a1a08184a0a980 box17503_14_gram231_run0_eq (box17503_14_gram231_run8_eq)

private def box17503_14_gram231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram231_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram231_left : Option (Grid 11) := box17503_14_gram231_leftRows.map Grid.ofRows
private theorem box17503_14_gram231_left_eq : splitChild? row17503Orientation.signs box17503_14_gram231_run8 0 0 1 8 (116816701597386) false = box17503_14_gram231_left := by decide +kernel

private def box17503_14_gram231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram231_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram231_right : Option (Grid 11) := box17503_14_gram231_rightRows.map Grid.ofRows
private theorem box17503_14_gram231_right_eq : splitChild? row17503Orientation.signs box17503_14_gram231_run8 0 0 1 8 (116816701597386) true = box17503_14_gram231_right := by decide +kernel

private def box17503_14_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram231_left.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084718387a184a1a381a081908140818031))).map Grid.toRows)
private def box17503_14_gram232_run0 : Option (Grid 11) := box17503_14_gram232_run0Rows.map Grid.ofRows
private theorem box17503_14_gram232_run0_eq : (box17503_14_gram231_left.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084718387a184a1a381a081908140818031)) = box17503_14_gram232_run0 := by decide +kernel

private def box17503_14_gram232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram232_run0.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084))).map Grid.toRows)
private def box17503_14_gram232_run8 : Option (Grid 11) := box17503_14_gram232_run8Rows.map Grid.ofRows
private theorem box17503_14_gram232_run8_eq : (box17503_14_gram232_run0.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084)) = box17503_14_gram232_run8 := by decide +kernel

private def box17503_14_gram232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram232_run8.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a1))).map Grid.toRows)
private def box17503_14_gram232_run16 : Option (Grid 11) := box17503_14_gram232_run16Rows.map Grid.ofRows
private theorem box17503_14_gram232_run16_eq : (box17503_14_gram232_run8.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a1)) = box17503_14_gram232_run16 := by decide +kernel

private def box17503_14_gram232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram232_run16.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a7))).map Grid.toRows)
private def box17503_14_gram232_run24 : Option (Grid 11) := box17503_14_gram232_run24Rows.map Grid.ofRows
private theorem box17503_14_gram232_run24_eq : (box17503_14_gram232_run16.bind (run row17503Orientation.signs 8 0xa291a271a9212130a920321021a932a821a7)) = box17503_14_gram232_run24 := by decide +kernel

private def box17503_14_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram232_run24.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_14_gram232_run32 : Option (Grid 11) := box17503_14_gram232_run32Rows.map Grid.ofRows
private theorem box17503_14_gram232_run32_eq : (box17503_14_gram232_run24.bind (run row17503Orientation.signs 1 0xa291)) = box17503_14_gram232_run32 := by decide +kernel

private theorem box17503_14_gram232_run : box17503_14_gram231_left.bind (run row17503Orientation.signs 33 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084718387a184a1a381a081908140818031) = box17503_14_gram232_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084718387a184a1a381a081908140818031 box17503_14_gram232_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084 box17503_14_gram232_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a1 box17503_14_gram232_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a271a9212130a920321021a932a821a7 box17503_14_gram232_run24_eq (box17503_14_gram232_run32_eq))))

def box17503_14_gram232 : Tree 11 := .close 33 0xa291a271a9212130a920321021a932a821a77296927682a572a5a28590a2a08275a192a182a1a251a980218051a891849084718387a184a1a381a081908140818031
private theorem box17503_14_gram232_checked : box17503_14_gram232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram231_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram232_run (by decide +kernel)

private def box17503_14_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram231_right.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a851a850a8918484a1a381a08190818031))).map Grid.toRows)
private def box17503_14_gram233_run0 : Option (Grid 11) := box17503_14_gram233_run0Rows.map Grid.ofRows
private theorem box17503_14_gram233_run0_eq : (box17503_14_gram231_right.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a851a850a8918484a1a381a08190818031)) = box17503_14_gram233_run0 := by decide +kernel

private def box17503_14_gram233_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram233_run0.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a8))).map Grid.toRows)
private def box17503_14_gram233_run8 : Option (Grid 11) := box17503_14_gram233_run8Rows.map Grid.ofRows
private theorem box17503_14_gram233_run8_eq : (box17503_14_gram233_run0.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a8)) = box17503_14_gram233_run8 := by decide +kernel

private def box17503_14_gram233_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram233_run8.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a1))).map Grid.toRows)
private def box17503_14_gram233_run16 : Option (Grid 11) := box17503_14_gram233_run16Rows.map Grid.ofRows
private theorem box17503_14_gram233_run16_eq : (box17503_14_gram233_run8.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a1)) = box17503_14_gram233_run16 := by decide +kernel

private def box17503_14_gram233_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram233_run16.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296))).map Grid.toRows)
private def box17503_14_gram233_run24 : Option (Grid 11) := box17503_14_gram233_run24Rows.map Grid.ofRows
private theorem box17503_14_gram233_run24_eq : (box17503_14_gram233_run16.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296)) = box17503_14_gram233_run24 := by decide +kernel

private def box17503_14_gram233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram233_run24.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271))).map Grid.toRows)
private def box17503_14_gram233_run32 : Option (Grid 11) := box17503_14_gram233_run32Rows.map Grid.ofRows
private theorem box17503_14_gram233_run32_eq : (box17503_14_gram233_run24.bind (run row17503Orientation.signs 8 0x217661947183645354a265929582637292a172a13281a271)) = box17503_14_gram233_run32 := by decide +kernel

private def box17503_14_gram233_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram233_run32.bind (run row17503Orientation.signs 4 0x2176619471836453))).map Grid.toRows)
private def box17503_14_gram233_run40 : Option (Grid 11) := box17503_14_gram233_run40Rows.map Grid.ofRows
private theorem box17503_14_gram233_run40_eq : (box17503_14_gram233_run32.bind (run row17503Orientation.signs 4 0x2176619471836453)) = box17503_14_gram233_run40 := by decide +kernel

private theorem box17503_14_gram233_run : box17503_14_gram231_right.bind (run row17503Orientation.signs 44 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a851a850a8918484a1a381a08190818031) = box17503_14_gram233_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a851a850a8918484a1a381a08190818031 box17503_14_gram233_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a8 box17503_14_gram233_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a1 box17503_14_gram233_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296 box17503_14_gram233_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x217661947183645354a265929582637292a172a13281a271 box17503_14_gram233_run32_eq (box17503_14_gram233_run40_eq)))))

def box17503_14_gram233 : Tree 11 := .close 44 0x217661947183645354a265929582637292a172a13281a271872182a0428091802180321072964296927682a5a28590a292a182a172a190a143814081a25142a0a9802180215053a851a850a8918484a1a381a08190818031
private theorem box17503_14_gram233_checked : box17503_14_gram233.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram231_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram233_run (by decide +kernel)

def box17503_14_gram231 : Tree 11 := .split 16 0x64a9a98082a597a19081a251a98095a875a851a89184908490a1a08184a0a980 1 8 (116816701597386) box17503_14_gram232 box17503_14_gram233
private theorem box17503_14_gram231_checked : box17503_14_gram231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram230_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram231_run box17503_14_gram231_left_eq box17503_14_gram231_right_eq box17503_14_gram232_checked box17503_14_gram233_checked

private def box17503_14_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram230_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1918484a0a98082a590844081a251904151a884a140a1a081))).map Grid.toRows)
private def box17503_14_gram234_run0 : Option (Grid 11) := box17503_14_gram234_run0Rows.map Grid.ofRows
private theorem box17503_14_gram234_run0_eq : (box17503_14_gram230_right.bind (run row17503Orientation.signs 8 0x90a1a98090a1918484a0a98082a590844081a251904151a884a140a1a081)) = box17503_14_gram234_run0 := by decide +kernel

private def box17503_14_gram234_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram234_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1918484a0a98082a5))).map Grid.toRows)
private def box17503_14_gram234_run8 : Option (Grid 11) := box17503_14_gram234_run8Rows.map Grid.ofRows
private theorem box17503_14_gram234_run8_eq : (box17503_14_gram234_run0.bind (run row17503Orientation.signs 7 0x90a1a98090a1918484a0a98082a5)) = box17503_14_gram234_run8 := by decide +kernel

private theorem box17503_14_gram234_run : box17503_14_gram230_right.bind (run row17503Orientation.signs 15 0x90a1a98090a1918484a0a98082a590844081a251904151a884a140a1a081) = box17503_14_gram234_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a1a98090a1918484a0a98082a590844081a251904151a884a140a1a081 box17503_14_gram234_run0_eq (box17503_14_gram234_run8_eq)

private def box17503_14_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram234_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram234_left : Option (Grid 11) := box17503_14_gram234_leftRows.map Grid.ofRows
private theorem box17503_14_gram234_left_eq : splitChild? row17503Orientation.signs box17503_14_gram234_run8 0 0 1 8 (116816701597386) false = box17503_14_gram234_left := by decide +kernel

private def box17503_14_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram234_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram234_right : Option (Grid 11) := box17503_14_gram234_rightRows.map Grid.ofRows
private theorem box17503_14_gram234_right_eq : splitChild? row17503Orientation.signs box17503_14_gram234_run8 0 0 1 8 (116816701597386) true = box17503_14_gram234_right := by decide +kernel

private def box17503_14_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram234_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a251a980218082a5a28591849084718387a184a182a1a0819081408187318031))).map Grid.toRows)
private def box17503_14_gram235_run0 : Option (Grid 11) := box17503_14_gram235_run0Rows.map Grid.ofRows
private theorem box17503_14_gram235_run0_eq : (box17503_14_gram234_left.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a251a980218082a5a28591849084718387a184a182a1a0819081408187318031)) = box17503_14_gram235_run0 := by decide +kernel

private def box17503_14_gram235_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram235_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a251a980218082a5a285918490847183))).map Grid.toRows)
private def box17503_14_gram235_run8 : Option (Grid 11) := box17503_14_gram235_run8Rows.map Grid.ofRows
private theorem box17503_14_gram235_run8_eq : (box17503_14_gram235_run0.bind (run row17503Orientation.signs 8 0x927697a192a1a2817281a251a980218082a5a285918490847183)) = box17503_14_gram235_run8 := by decide +kernel

private def box17503_14_gram235_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram235_run8.bind (run row17503Orientation.signs 5 0x927697a192a1a2817281))).map Grid.toRows)
private def box17503_14_gram235_run16 : Option (Grid 11) := box17503_14_gram235_run16Rows.map Grid.ofRows
private theorem box17503_14_gram235_run16_eq : (box17503_14_gram235_run8.bind (run row17503Orientation.signs 5 0x927697a192a1a2817281)) = box17503_14_gram235_run16 := by decide +kernel

private theorem box17503_14_gram235_run : box17503_14_gram234_left.bind (run row17503Orientation.signs 21 0x927697a192a1a2817281a251a980218082a5a28591849084718387a184a182a1a0819081408187318031) = box17503_14_gram235_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x927697a192a1a2817281a251a980218082a5a28591849084718387a184a182a1a0819081408187318031 box17503_14_gram235_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x927697a192a1a2817281a251a980218082a5a285918490847183 box17503_14_gram235_run8_eq (box17503_14_gram235_run16_eq))

def box17503_14_gram235 : Tree 11 := .close 21 0x927697a192a1a2817281a251a980218082a5a28591849084718387a184a182a1a0819081408187318031
private theorem box17503_14_gram235_checked : box17503_14_gram235.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram234_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram235_run (by decide +kernel)

private def box17503_14_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram234_right.bind (run row17503Orientation.signs 8 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a9802180215051a850a89184a08190818031))).map Grid.toRows)
private def box17503_14_gram236_run0 : Option (Grid 11) := box17503_14_gram236_run0Rows.map Grid.ofRows
private theorem box17503_14_gram236_run0_eq : (box17503_14_gram234_right.bind (run row17503Orientation.signs 8 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a9802180215051a850a89184a08190818031)) = box17503_14_gram236_run0 := by decide +kernel

private def box17503_14_gram236_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram236_run0.bind (run row17503Orientation.signs 8 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a980))).map Grid.toRows)
private def box17503_14_gram236_run8 : Option (Grid 11) := box17503_14_gram236_run8Rows.map Grid.ofRows
private theorem box17503_14_gram236_run8_eq : (box17503_14_gram236_run0.bind (run row17503Orientation.signs 8 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a980)) = box17503_14_gram236_run8 := by decide +kernel

private def box17503_14_gram236_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram236_run8.bind (run row17503Orientation.signs 6 0xa852a27182a021a072969276))).map Grid.toRows)
private def box17503_14_gram236_run16 : Option (Grid 11) := box17503_14_gram236_run16Rows.map Grid.ofRows
private theorem box17503_14_gram236_run16_eq : (box17503_14_gram236_run8.bind (run row17503Orientation.signs 6 0xa852a27182a021a072969276)) = box17503_14_gram236_run16 := by decide +kernel

private theorem box17503_14_gram236_run : box17503_14_gram234_right.bind (run row17503Orientation.signs 22 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a9802180215051a850a89184a08190818031) = box17503_14_gram236_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a9802180215051a850a89184a08190818031 box17503_14_gram236_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a980 box17503_14_gram236_run8_eq (box17503_14_gram236_run16_eq))

def box17503_14_gram236 : Tree 11 := .close 22 0xa852a27182a021a072969276a285a08297a192a172a1a25182a0a9802180215051a850a89184a08190818031
private theorem box17503_14_gram236_checked : box17503_14_gram236.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram234_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram236_run (by decide +kernel)

def box17503_14_gram234 : Tree 11 := .split 15 0x90a1a98090a1918484a0a98082a590844081a251904151a884a140a1a081 1 8 (116816701597386) box17503_14_gram235 box17503_14_gram236
private theorem box17503_14_gram234_checked : box17503_14_gram234.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram230_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram234_run box17503_14_gram234_left_eq box17503_14_gram234_right_eq box17503_14_gram235_checked box17503_14_gram236_checked

def box17503_14_gram230 : Tree 11 := .split 7 0x518353a8a310918484a1a081a371 8 10 (-163680793849423) box17503_14_gram231 box17503_14_gram234
private theorem box17503_14_gram230_checked : box17503_14_gram230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram229_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram230_run box17503_14_gram230_left_eq box17503_14_gram230_right_eq box17503_14_gram231_checked box17503_14_gram234_checked

private def box17503_14_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram229_right.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_14_gram237_run0 : Option (Grid 11) := box17503_14_gram237_run0Rows.map Grid.ofRows
private theorem box17503_14_gram237_run0_eq : (box17503_14_gram229_right.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_14_gram237_run0 := by decide +kernel

private theorem box17503_14_gram237_run : box17503_14_gram229_right.bind (run row17503Orientation.signs 1 0x91a4) = box17503_14_gram237_run0 :=
  box17503_14_gram237_run0_eq

private def box17503_14_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram237_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram237_left : Option (Grid 11) := box17503_14_gram237_leftRows.map Grid.ofRows
private theorem box17503_14_gram237_left_eq : splitChild? row17503Orientation.signs box17503_14_gram237_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram237_left := by decide +kernel

private def box17503_14_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram237_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram237_right : Option (Grid 11) := box17503_14_gram237_rightRows.map Grid.ofRows
private theorem box17503_14_gram237_right_eq : splitChild? row17503Orientation.signs box17503_14_gram237_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram237_right := by decide +kernel

private def box17503_14_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram237_left.bind (run row17503Orientation.signs 8 0x74a190a17481a31095a875a853a891a887a184a1a081a980))).map Grid.toRows)
private def box17503_14_gram238_run0 : Option (Grid 11) := box17503_14_gram238_run0Rows.map Grid.ofRows
private theorem box17503_14_gram238_run0_eq : (box17503_14_gram237_left.bind (run row17503Orientation.signs 8 0x74a190a17481a31095a875a853a891a887a184a1a081a980)) = box17503_14_gram238_run0 := by decide +kernel

private def box17503_14_gram238_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram238_run0.bind (run row17503Orientation.signs 4 0x74a190a17481a310))).map Grid.toRows)
private def box17503_14_gram238_run8 : Option (Grid 11) := box17503_14_gram238_run8Rows.map Grid.ofRows
private theorem box17503_14_gram238_run8_eq : (box17503_14_gram238_run0.bind (run row17503Orientation.signs 4 0x74a190a17481a310)) = box17503_14_gram238_run8 := by decide +kernel

private theorem box17503_14_gram238_run : box17503_14_gram237_left.bind (run row17503Orientation.signs 12 0x74a190a17481a31095a875a853a891a887a184a1a081a980) = box17503_14_gram238_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x74a190a17481a31095a875a853a891a887a184a1a081a980 box17503_14_gram238_run0_eq (box17503_14_gram238_run8_eq)

private def box17503_14_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram238_run8 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram238_left : Option (Grid 11) := box17503_14_gram238_leftRows.map Grid.ofRows
private theorem box17503_14_gram238_left_eq : splitChild? row17503Orientation.signs box17503_14_gram238_run8 0 0 1 8 (116816701597386) false = box17503_14_gram238_left := by decide +kernel

private def box17503_14_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram238_run8 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram238_right : Option (Grid 11) := box17503_14_gram238_rightRows.map Grid.ofRows
private theorem box17503_14_gram238_right_eq : splitChild? row17503Orientation.signs box17503_14_gram238_run8 0 0 1 8 (116816701597386) true = box17503_14_gram238_right := by decide +kernel

private def box17503_14_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram238_left.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a980218051a850a85187518387a1a08190818031))).map Grid.toRows)
private def box17503_14_gram239_run0 : Option (Grid 11) := box17503_14_gram239_run0Rows.map Grid.ofRows
private theorem box17503_14_gram239_run0_eq : (box17503_14_gram238_left.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a980218051a850a85187518387a1a08190818031)) = box17503_14_gram239_run0 := by decide +kernel

private def box17503_14_gram239_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram239_run0.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a9802180))).map Grid.toRows)
private def box17503_14_gram239_run8 : Option (Grid 11) := box17503_14_gram239_run8Rows.map Grid.ofRows
private theorem box17503_14_gram239_run8_eq : (box17503_14_gram239_run0.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a9802180)) = box17503_14_gram239_run8 := by decide +kernel

private def box17503_14_gram239_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram239_run8.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5))).map Grid.toRows)
private def box17503_14_gram239_run16 : Option (Grid 11) := box17503_14_gram239_run16Rows.map Grid.ofRows
private theorem box17503_14_gram239_run16_eq : (box17503_14_gram239_run8.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5)) = box17503_14_gram239_run16 := by decide +kernel

private def box17503_14_gram239_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram239_run16.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a1))).map Grid.toRows)
private def box17503_14_gram239_run24 : Option (Grid 11) := box17503_14_gram239_run24Rows.map Grid.ofRows
private theorem box17503_14_gram239_run24_eq : (box17503_14_gram239_run16.bind (run row17503Orientation.signs 8 0x864242a121808240427682a5a285869292a172a1)) = box17503_14_gram239_run24 := by decide +kernel

private def box17503_14_gram239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram239_run24.bind (run row17503Orientation.signs 2 0x864242a1))).map Grid.toRows)
private def box17503_14_gram239_run32 : Option (Grid 11) := box17503_14_gram239_run32Rows.map Grid.ofRows
private theorem box17503_14_gram239_run32_eq : (box17503_14_gram239_run24.bind (run row17503Orientation.signs 2 0x864242a1)) = box17503_14_gram239_run32 := by decide +kernel

private theorem box17503_14_gram239_run : box17503_14_gram238_left.bind (run row17503Orientation.signs 34 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a980218051a850a85187518387a1a08190818031) = box17503_14_gram239_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a980218051a850a85187518387a1a08190818031 box17503_14_gram239_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a9802180 box17503_14_gram239_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5 box17503_14_gram239_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x864242a121808240427682a5a285869292a172a1 box17503_14_gram239_run24_eq (box17503_14_gram239_run32_eq))))

def box17503_14_gram239 : Tree 11 := .close 34 0x864242a121808240427682a5a285869292a172a184a082a06480a28042802180729682a5605292a14081a25182a042a0a980218051a850a85187518387a1a08190818031
private theorem box17503_14_gram239_checked : box17503_14_gram239.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram238_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram239_run (by decide +kernel)

private def box17503_14_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram238_right.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a891a8718387a184a1a381a08190818031))).map Grid.toRows)
private def box17503_14_gram240_run0 : Option (Grid 11) := box17503_14_gram240_run0Rows.map Grid.ofRows
private theorem box17503_14_gram240_run0_eq : (box17503_14_gram238_right.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a891a8718387a184a1a381a08190818031)) = box17503_14_gram240_run0 := by decide +kernel

private def box17503_14_gram240_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram240_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a8))).map Grid.toRows)
private def box17503_14_gram240_run8 : Option (Grid 11) := box17503_14_gram240_run8Rows.map Grid.ofRows
private theorem box17503_14_gram240_run8_eq : (box17503_14_gram240_run0.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a8)) = box17503_14_gram240_run8 := by decide +kernel

private def box17503_14_gram240_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram240_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5))).map Grid.toRows)
private def box17503_14_gram240_run16 : Option (Grid 11) := box17503_14_gram240_run16Rows.map Grid.ofRows
private theorem box17503_14_gram240_run16_eq : (box17503_14_gram240_run8.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5)) = box17503_14_gram240_run16 := by decide +kernel

private def box17503_14_gram240_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram240_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a2859543))).map Grid.toRows)
private def box17503_14_gram240_run24 : Option (Grid 11) := box17503_14_gram240_run24Rows.map Grid.ofRows
private theorem box17503_14_gram240_run24_eq : (box17503_14_gram240_run16.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a2859543)) = box17503_14_gram240_run24 := by decide +kernel

private def box17503_14_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram240_run24.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a2718721))).map Grid.toRows)
private def box17503_14_gram240_run32 : Option (Grid 11) := box17503_14_gram240_run32Rows.map Grid.ofRows
private theorem box17503_14_gram240_run32_eq : (box17503_14_gram240_run24.bind (run row17503Orientation.signs 8 0x21766194718364536592637292a172a13281a2718721)) = box17503_14_gram240_run32 := by decide +kernel

private def box17503_14_gram240_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram240_run32.bind (run row17503Orientation.signs 3 0x217661947183))).map Grid.toRows)
private def box17503_14_gram240_run40 : Option (Grid 11) := box17503_14_gram240_run40Rows.map Grid.ofRows
private theorem box17503_14_gram240_run40_eq : (box17503_14_gram240_run32.bind (run row17503Orientation.signs 3 0x217661947183)) = box17503_14_gram240_run40 := by decide +kernel

private theorem box17503_14_gram240_run : box17503_14_gram238_right.bind (run row17503Orientation.signs 43 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a891a8718387a184a1a381a08190818031) = box17503_14_gram240_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a891a8718387a184a1a381a08190818031 box17503_14_gram240_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a8 box17503_14_gram240_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5 box17503_14_gram240_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a2859543 box17503_14_gram240_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194718364536592637292a172a13281a2718721 box17503_14_gram240_run32_eq (box17503_14_gram240_run40_eq)))))

def box17503_14_gram240 : Tree 11 := .close 43 0x21766194718364536592637292a172a13281a27187212180612032107296927682a5a285954354a192a172a1a25182a0218051a882a5a285518397a19381438182a0a98053a891a8718387a184a1a381a08190818031
private theorem box17503_14_gram240_checked : box17503_14_gram240.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram238_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram240_run (by decide +kernel)

def box17503_14_gram238 : Tree 11 := .split 12 0x74a190a17481a31095a875a853a891a887a184a1a081a980 1 8 (116816701597386) box17503_14_gram239 box17503_14_gram240
private theorem box17503_14_gram238_checked : box17503_14_gram238.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram237_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram238_run box17503_14_gram238_left_eq box17503_14_gram238_right_eq box17503_14_gram239_checked box17503_14_gram240_checked

private def box17503_14_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram237_right.bind (run row17503Orientation.signs 6 0xa980512050a8918484a1a081))).map Grid.toRows)
private def box17503_14_gram241_run0 : Option (Grid 11) := box17503_14_gram241_run0Rows.map Grid.ofRows
private theorem box17503_14_gram241_run0_eq : (box17503_14_gram237_right.bind (run row17503Orientation.signs 6 0xa980512050a8918484a1a081)) = box17503_14_gram241_run0 := by decide +kernel

private theorem box17503_14_gram241_run : box17503_14_gram237_right.bind (run row17503Orientation.signs 6 0xa980512050a8918484a1a081) = box17503_14_gram241_run0 :=
  box17503_14_gram241_run0_eq

private def box17503_14_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram241_run0 0 0 1 8 (116816701597386) false).map Grid.toRows)
private def box17503_14_gram241_left : Option (Grid 11) := box17503_14_gram241_leftRows.map Grid.ofRows
private theorem box17503_14_gram241_left_eq : splitChild? row17503Orientation.signs box17503_14_gram241_run0 0 0 1 8 (116816701597386) false = box17503_14_gram241_left := by decide +kernel

private def box17503_14_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram241_run0 0 0 1 8 (116816701597386) true).map Grid.toRows)
private def box17503_14_gram241_right : Option (Grid 11) := box17503_14_gram241_rightRows.map Grid.ofRows
private theorem box17503_14_gram241_right_eq : splitChild? row17503Orientation.signs box17503_14_gram241_run0 0 0 1 8 (116816701597386) true = box17503_14_gram241_right := by decide +kernel

private def box17503_14_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram241_left.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a08282a190814081a25184a0218051a890a1a08140818031))).map Grid.toRows)
private def box17503_14_gram242_run0 : Option (Grid 11) := box17503_14_gram242_run0Rows.map Grid.ofRows
private theorem box17503_14_gram242_run0_eq : (box17503_14_gram241_left.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a08282a190814081a25184a0218051a890a1a08140818031)) = box17503_14_gram242_run0 := by decide +kernel

private def box17503_14_gram242_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram242_run0.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a08282a190814081))).map Grid.toRows)
private def box17503_14_gram242_run8 : Option (Grid 11) := box17503_14_gram242_run8Rows.map Grid.ofRows
private theorem box17503_14_gram242_run8_eq : (box17503_14_gram242_run0.bind (run row17503Orientation.signs 8 0x809490a2408184a092a0a980a2859084a08282a190814081)) = box17503_14_gram242_run8 := by decide +kernel

private def box17503_14_gram242_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram242_run8.bind (run row17503Orientation.signs 4 0x809490a2408184a0))).map Grid.toRows)
private def box17503_14_gram242_run16 : Option (Grid 11) := box17503_14_gram242_run16Rows.map Grid.ofRows
private theorem box17503_14_gram242_run16_eq : (box17503_14_gram242_run8.bind (run row17503Orientation.signs 4 0x809490a2408184a0)) = box17503_14_gram242_run16 := by decide +kernel

private theorem box17503_14_gram242_run : box17503_14_gram241_left.bind (run row17503Orientation.signs 20 0x809490a2408184a092a0a980a2859084a08282a190814081a25184a0218051a890a1a08140818031) = box17503_14_gram242_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x809490a2408184a092a0a980a2859084a08282a190814081a25184a0218051a890a1a08140818031 box17503_14_gram242_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x809490a2408184a092a0a980a2859084a08282a190814081 box17503_14_gram242_run8_eq (box17503_14_gram242_run16_eq))

def box17503_14_gram242 : Tree 11 := .close 20 0x809490a2408184a092a0a980a2859084a08282a190814081a25184a0218051a890a1a08140818031
private theorem box17503_14_gram242_checked : box17503_14_gram242.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram241_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram242_run (by decide +kernel)

private def box17503_14_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram241_right.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180215051a850a8918484a190a1a0818031))).map Grid.toRows)
private def box17503_14_gram243_run0 : Option (Grid 11) := box17503_14_gram243_run0Rows.map Grid.ofRows
private theorem box17503_14_gram243_run0_eq : (box17503_14_gram241_right.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180215051a850a8918484a190a1a0818031)) = box17503_14_gram243_run0 := by decide +kernel

private def box17503_14_gram243_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram243_run0.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180))).map Grid.toRows)
private def box17503_14_gram243_run8 : Option (Grid 11) := box17503_14_gram243_run8Rows.map Grid.ofRows
private theorem box17503_14_gram243_run8_eq : (box17503_14_gram243_run0.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180)) = box17503_14_gram243_run8 := by decide +kernel

private def box17503_14_gram243_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram243_run8.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285))).map Grid.toRows)
private def box17503_14_gram243_run16 : Option (Grid 11) := box17503_14_gram243_run16Rows.map Grid.ofRows
private theorem box17503_14_gram243_run16_eq : (box17503_14_gram243_run8.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285)) = box17503_14_gram243_run16 := by decide +kernel

private def box17503_14_gram243_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram243_run16.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a2))).map Grid.toRows)
private def box17503_14_gram243_run24 : Option (Grid 11) := box17503_14_gram243_run24Rows.map Grid.ofRows
private theorem box17503_14_gram243_run24_eq : (box17503_14_gram243_run16.bind (run row17503Orientation.signs 8 0x846242a121a086908490648082a5a28590a2)) = box17503_14_gram243_run24 := by decide +kernel

private def box17503_14_gram243_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram243_run24.bind (run row17503Orientation.signs 1 0x8462))).map Grid.toRows)
private def box17503_14_gram243_run32 : Option (Grid 11) := box17503_14_gram243_run32Rows.map Grid.ofRows
private theorem box17503_14_gram243_run32_eq : (box17503_14_gram243_run24.bind (run row17503Orientation.signs 1 0x8462)) = box17503_14_gram243_run32 := by decide +kernel

private theorem box17503_14_gram243_run : box17503_14_gram241_right.bind (run row17503Orientation.signs 33 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180215051a850a8918484a190a1a0818031) = box17503_14_gram243_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180215051a850a8918484a190a1a0818031 box17503_14_gram243_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180 box17503_14_gram243_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285 box17503_14_gram243_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x846242a121a086908490648082a5a28590a2 box17503_14_gram243_run24_eq (box17503_14_gram243_run32_eq))))

def box17503_14_gram243 : Tree 11 := .close 33 0x846242a121a086908490648082a5a28590a28692a08292a182a021a0a98082a5a285a082605290814081a25182a042a02180215051a850a8918484a190a1a0818031
private theorem box17503_14_gram243_checked : box17503_14_gram243.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram241_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram243_run (by decide +kernel)

def box17503_14_gram241 : Tree 11 := .split 6 0xa980512050a8918484a1a081 1 8 (116816701597386) box17503_14_gram242 box17503_14_gram243
private theorem box17503_14_gram241_checked : box17503_14_gram241.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram237_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram241_run box17503_14_gram241_left_eq box17503_14_gram241_right_eq box17503_14_gram242_checked box17503_14_gram243_checked

def box17503_14_gram237 : Tree 11 := .split 1 0x91a4 8 10 (-163680793849423) box17503_14_gram238 box17503_14_gram241
private theorem box17503_14_gram237_checked : box17503_14_gram237.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram229_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram237_run box17503_14_gram237_left_eq box17503_14_gram237_right_eq box17503_14_gram238_checked box17503_14_gram241_checked

def box17503_14_gram229 : Tree 11 := .split 4 0xa041904140818031 1 10 (89710961707705) box17503_14_gram230 box17503_14_gram237
private theorem box17503_14_gram229_checked : box17503_14_gram229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram228_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram229_run box17503_14_gram229_left_eq box17503_14_gram229_right_eq box17503_14_gram230_checked box17503_14_gram237_checked

private def box17503_14_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram228_right.bind (run row17503Orientation.signs 3 0x438190414081))).map Grid.toRows)
private def box17503_14_gram244_run0 : Option (Grid 11) := box17503_14_gram244_run0Rows.map Grid.ofRows
private theorem box17503_14_gram244_run0_eq : (box17503_14_gram228_right.bind (run row17503Orientation.signs 3 0x438190414081)) = box17503_14_gram244_run0 := by decide +kernel

private theorem box17503_14_gram244_run : box17503_14_gram228_right.bind (run row17503Orientation.signs 3 0x438190414081) = box17503_14_gram244_run0 :=
  box17503_14_gram244_run0_eq

private def box17503_14_gram244_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram244_run0 0 0 1 10 (89710961707705) false).map Grid.toRows)
private def box17503_14_gram244_left : Option (Grid 11) := box17503_14_gram244_leftRows.map Grid.ofRows
private theorem box17503_14_gram244_left_eq : splitChild? row17503Orientation.signs box17503_14_gram244_run0 0 0 1 10 (89710961707705) false = box17503_14_gram244_left := by decide +kernel

private def box17503_14_gram244_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram244_run0 0 0 1 10 (89710961707705) true).map Grid.toRows)
private def box17503_14_gram244_right : Option (Grid 11) := box17503_14_gram244_rightRows.map Grid.ofRows
private theorem box17503_14_gram244_right_eq : splitChild? row17503Orientation.signs box17503_14_gram244_run0 0 0 1 10 (89710961707705) true = box17503_14_gram244_right := by decide +kernel

private def box17503_14_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram244_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram245_run0 : Option (Grid 11) := box17503_14_gram245_run0Rows.map Grid.ofRows
private theorem box17503_14_gram245_run0_eq : (box17503_14_gram244_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram245_run0 := by decide +kernel

private theorem box17503_14_gram245_run : box17503_14_gram244_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram245_run0 :=
  box17503_14_gram245_run0_eq

private def box17503_14_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram245_run0 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram245_left : Option (Grid 11) := box17503_14_gram245_leftRows.map Grid.ofRows
private theorem box17503_14_gram245_left_eq : splitChild? row17503Orientation.signs box17503_14_gram245_run0 0 0 8 10 (-163680793849423) false = box17503_14_gram245_left := by decide +kernel

private def box17503_14_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram245_run0 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram245_right : Option (Grid 11) := box17503_14_gram245_rightRows.map Grid.ofRows
private theorem box17503_14_gram245_right_eq : splitChild? row17503Orientation.signs box17503_14_gram245_run0 0 0 8 10 (-163680793849423) true = box17503_14_gram245_right := by decide +kernel

private def box17503_14_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram245_left.bind (run row17503Orientation.signs 8 0x90a1a041403197a14381a9419184718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram246_run0 : Option (Grid 11) := box17503_14_gram246_run0Rows.map Grid.ofRows
private theorem box17503_14_gram246_run0_eq : (box17503_14_gram245_left.bind (run row17503Orientation.signs 8 0x90a1a041403197a14381a9419184718387a184a1a081)) = box17503_14_gram246_run0 := by decide +kernel

private def box17503_14_gram246_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram246_run0.bind (run row17503Orientation.signs 3 0x90a1a0414031))).map Grid.toRows)
private def box17503_14_gram246_run8 : Option (Grid 11) := box17503_14_gram246_run8Rows.map Grid.ofRows
private theorem box17503_14_gram246_run8_eq : (box17503_14_gram246_run0.bind (run row17503Orientation.signs 3 0x90a1a0414031)) = box17503_14_gram246_run8 := by decide +kernel

private theorem box17503_14_gram246_run : box17503_14_gram245_left.bind (run row17503Orientation.signs 11 0x90a1a041403197a14381a9419184718387a184a1a081) = box17503_14_gram246_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x90a1a041403197a14381a9419184718387a184a1a081 box17503_14_gram246_run0_eq (box17503_14_gram246_run8_eq)

private def box17503_14_gram246_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram246_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram246_left : Option (Grid 11) := box17503_14_gram246_leftRows.map Grid.ofRows
private theorem box17503_14_gram246_left_eq : splitChild? row17503Orientation.signs box17503_14_gram246_run8 0 0 1 8 (140773561118213) false = box17503_14_gram246_left := by decide +kernel

private def box17503_14_gram246_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram246_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram246_right : Option (Grid 11) := box17503_14_gram246_rightRows.map Grid.ofRows
private theorem box17503_14_gram246_right_eq : splitChild? row17503Orientation.signs box17503_14_gram246_run8 0 0 1 8 (140773561118213) true = box17503_14_gram246_right := by decide +kernel

private def box17503_14_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram246_left.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a592a172a1a25182312180321051a821a0a980512050a8a08190818031))).map Grid.toRows)
private def box17503_14_gram247_run0 : Option (Grid 11) := box17503_14_gram247_run0Rows.map Grid.ofRows
private theorem box17503_14_gram247_run0_eq : (box17503_14_gram246_left.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a592a172a1a25182312180321051a821a0a980512050a8a08190818031)) = box17503_14_gram247_run0 := by decide +kernel

private def box17503_14_gram247_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram247_run0.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a592a172a1a251823121803210))).map Grid.toRows)
private def box17503_14_gram247_run8 : Option (Grid 11) := box17503_14_gram247_run8Rows.map Grid.ofRows
private theorem box17503_14_gram247_run8_eq : (box17503_14_gram247_run0.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a592a172a1a251823121803210)) = box17503_14_gram247_run8 := by decide +kernel

private def box17503_14_gram247_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram247_run8.bind (run row17503Orientation.signs 4 0x821021a921a77296))).map Grid.toRows)
private def box17503_14_gram247_run16 : Option (Grid 11) := box17503_14_gram247_run16Rows.map Grid.ofRows
private theorem box17503_14_gram247_run16_eq : (box17503_14_gram247_run8.bind (run row17503Orientation.signs 4 0x821021a921a77296)) = box17503_14_gram247_run16 := by decide +kernel

private theorem box17503_14_gram247_run : box17503_14_gram246_left.bind (run row17503Orientation.signs 20 0x821021a921a77296927682a592a172a1a25182312180321051a821a0a980512050a8a08190818031) = box17503_14_gram247_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x821021a921a77296927682a592a172a1a25182312180321051a821a0a980512050a8a08190818031 box17503_14_gram247_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x821021a921a77296927682a592a172a1a251823121803210 box17503_14_gram247_run8_eq (box17503_14_gram247_run16_eq))

def box17503_14_gram247 : Tree 11 := .close 20 0x821021a921a77296927682a592a172a1a25182312180321051a821a0a980512050a8a08190818031
private theorem box17503_14_gram247_checked : box17503_14_gram247.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram246_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram247_run (by decide +kernel)

private def box17503_14_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram246_right.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8718387a184a1a3814381a08190818031))).map Grid.toRows)
private def box17503_14_gram248_run0 : Option (Grid 11) := box17503_14_gram248_run0Rows.map Grid.ofRows
private theorem box17503_14_gram248_run0_eq : (box17503_14_gram246_right.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8718387a184a1a3814381a08190818031)) = box17503_14_gram248_run0 := by decide +kernel

private def box17503_14_gram248_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram248_run0.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8))).map Grid.toRows)
private def box17503_14_gram248_run8 : Option (Grid 11) := box17503_14_gram248_run8Rows.map Grid.ofRows
private theorem box17503_14_gram248_run8_eq : (box17503_14_gram248_run0.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8)) = box17503_14_gram248_run8 := by decide +kernel

private def box17503_14_gram248_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram248_run8.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a980218032107296))).map Grid.toRows)
private def box17503_14_gram248_run16 : Option (Grid 11) := box17503_14_gram248_run16Rows.map Grid.ofRows
private theorem box17503_14_gram248_run16_eq : (box17503_14_gram248_run8.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a980218032107296)) = box17503_14_gram248_run16 := by decide +kernel

private def box17503_14_gram248_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram248_run16.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271))).map Grid.toRows)
private def box17503_14_gram248_run24 : Option (Grid 11) := box17503_14_gram248_run24Rows.map Grid.ofRows
private theorem box17503_14_gram248_run24_eq : (box17503_14_gram248_run16.bind (run row17503Orientation.signs 8 0xa721a2802130321032a8729682a5a28592a1a271)) = box17503_14_gram248_run24 := by decide +kernel

private def box17503_14_gram248_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram248_run24.bind (run row17503Orientation.signs 2 0xa721a280))).map Grid.toRows)
private def box17503_14_gram248_run32 : Option (Grid 11) := box17503_14_gram248_run32Rows.map Grid.ofRows
private theorem box17503_14_gram248_run32_eq : (box17503_14_gram248_run24.bind (run row17503Orientation.signs 2 0xa721a280)) = box17503_14_gram248_run32 := by decide +kernel

private theorem box17503_14_gram248_run : box17503_14_gram246_right.bind (run row17503Orientation.signs 34 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8718387a184a1a3814381a08190818031) = box17503_14_gram248_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8718387a184a1a3814381a08190818031 box17503_14_gram248_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8 box17503_14_gram248_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a980218032107296 box17503_14_gram248_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa721a2802130321032a8729682a5a28592a1a271 box17503_14_gram248_run24_eq (box17503_14_gram248_run32_eq))))

def box17503_14_gram248 : Tree 11 := .close 34 0xa721a2802130321032a8729682a5a28592a1a271a341a04182314031a98021803210729697a192a14381a041403121a0a98091a8718387a184a1a3814381a08190818031
private theorem box17503_14_gram248_checked : box17503_14_gram248.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram246_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram248_run (by decide +kernel)

def box17503_14_gram246 : Tree 11 := .split 11 0x90a1a041403197a14381a9419184718387a184a1a081 1 8 (140773561118213) box17503_14_gram247 box17503_14_gram248
private theorem box17503_14_gram246_checked : box17503_14_gram246.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram245_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram246_run box17503_14_gram246_left_eq box17503_14_gram246_right_eq box17503_14_gram247_checked box17503_14_gram248_checked

private def box17503_14_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram245_right.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_14_gram249_run0 : Option (Grid 11) := box17503_14_gram249_run0Rows.map Grid.ofRows
private theorem box17503_14_gram249_run0_eq : (box17503_14_gram245_right.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_14_gram249_run0 := by decide +kernel

private theorem box17503_14_gram249_run : box17503_14_gram245_right.bind (run row17503Orientation.signs 1 0x91a8) = box17503_14_gram249_run0 :=
  box17503_14_gram249_run0_eq

private def box17503_14_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram249_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram249_left : Option (Grid 11) := box17503_14_gram249_leftRows.map Grid.ofRows
private theorem box17503_14_gram249_left_eq : splitChild? row17503Orientation.signs box17503_14_gram249_run0 0 0 1 8 (140773561118213) false = box17503_14_gram249_left := by decide +kernel

private def box17503_14_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram249_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram249_right : Option (Grid 11) := box17503_14_gram249_rightRows.map Grid.ofRows
private theorem box17503_14_gram249_right_eq : splitChild? row17503Orientation.signs box17503_14_gram249_run0 0 0 1 8 (140773561118213) true = box17503_14_gram249_right := by decide +kernel

private def box17503_14_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram249_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a0a28597a182a0a98090a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram250_run0 : Option (Grid 11) := box17503_14_gram250_run0Rows.map Grid.ofRows
private theorem box17503_14_gram250_run0_eq : (box17503_14_gram249_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a182a021a0a28597a182a0a98090a1a981a0818031)) = box17503_14_gram250_run0 := by decide +kernel

private def box17503_14_gram250_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram250_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a021a0))).map Grid.toRows)
private def box17503_14_gram250_run8 : Option (Grid 11) := box17503_14_gram250_run8Rows.map Grid.ofRows
private theorem box17503_14_gram250_run8_eq : (box17503_14_gram250_run0.bind (run row17503Orientation.signs 6 0x21a77296a28592a182a021a0)) = box17503_14_gram250_run8 := by decide +kernel

private theorem box17503_14_gram250_run : box17503_14_gram249_left.bind (run row17503Orientation.signs 14 0x21a77296a28592a182a021a0a28597a182a0a98090a1a981a0818031) = box17503_14_gram250_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a182a021a0a28597a182a0a98090a1a981a0818031 box17503_14_gram250_run0_eq (box17503_14_gram250_run8_eq)

def box17503_14_gram250 : Tree 11 := .close 14 0x21a77296a28592a182a021a0a28597a182a0a98090a1a981a0818031
private theorem box17503_14_gram250_checked : box17503_14_gram250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram249_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram250_run (by decide +kernel)

private def box17503_14_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram249_right.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980512050a8718387a190a1a981a0818031))).map Grid.toRows)
private def box17503_14_gram251_run0 : Option (Grid 11) := box17503_14_gram251_run0Rows.map Grid.ofRows
private theorem box17503_14_gram251_run0_eq : (box17503_14_gram249_right.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980512050a8718387a190a1a981a0818031)) = box17503_14_gram251_run0 := by decide +kernel

private def box17503_14_gram251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram251_run0.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980))).map Grid.toRows)
private def box17503_14_gram251_run8 : Option (Grid 11) := box17503_14_gram251_run8Rows.map Grid.ofRows
private theorem box17503_14_gram251_run8_eq : (box17503_14_gram251_run0.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980)) = box17503_14_gram251_run8 := by decide +kernel

private def box17503_14_gram251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram251_run8.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a5a28592a172a1a25182a0a9802180))).map Grid.toRows)
private def box17503_14_gram251_run16 : Option (Grid 11) := box17503_14_gram251_run16Rows.map Grid.ofRows
private theorem box17503_14_gram251_run16_eq : (box17503_14_gram251_run8.bind (run row17503Orientation.signs 8 0x821021a921a77296927682a5a28592a172a1a25182a0a9802180)) = box17503_14_gram251_run16 := by decide +kernel

private def box17503_14_gram251_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram251_run16.bind (run row17503Orientation.signs 5 0x821021a921a772969276))).map Grid.toRows)
private def box17503_14_gram251_run24 : Option (Grid 11) := box17503_14_gram251_run24Rows.map Grid.ofRows
private theorem box17503_14_gram251_run24_eq : (box17503_14_gram251_run16.bind (run row17503Orientation.signs 5 0x821021a921a772969276)) = box17503_14_gram251_run24 := by decide +kernel

private theorem box17503_14_gram251_run : box17503_14_gram249_right.bind (run row17503Orientation.signs 29 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980512050a8718387a190a1a981a0818031) = box17503_14_gram251_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980512050a8718387a190a1a981a0818031 box17503_14_gram251_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980 box17503_14_gram251_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x821021a921a77296927682a5a28592a172a1a25182a0a9802180 box17503_14_gram251_run16_eq (box17503_14_gram251_run24_eq)))

def box17503_14_gram251 : Tree 11 := .close 29 0x821021a921a77296927682a5a28592a172a1a25182a0a980218051a882a5a28597a190a182a021a0a980512050a8718387a190a1a981a0818031
private theorem box17503_14_gram251_checked : box17503_14_gram251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram249_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram251_run (by decide +kernel)

def box17503_14_gram249 : Tree 11 := .split 1 0x91a8 1 8 (140773561118213) box17503_14_gram250 box17503_14_gram251
private theorem box17503_14_gram249_checked : box17503_14_gram249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram245_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram249_run box17503_14_gram249_left_eq box17503_14_gram249_right_eq box17503_14_gram250_checked box17503_14_gram251_checked

def box17503_14_gram245 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-163680793849423) box17503_14_gram246 box17503_14_gram249
private theorem box17503_14_gram245_checked : box17503_14_gram245.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram244_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram245_run box17503_14_gram245_left_eq box17503_14_gram245_right_eq box17503_14_gram246_checked box17503_14_gram249_checked

private def box17503_14_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram244_right.bind (run row17503Orientation.signs 8 0x90a1a041403197a14381a94191a891a47483718387a184a1a081))).map Grid.toRows)
private def box17503_14_gram252_run0 : Option (Grid 11) := box17503_14_gram252_run0Rows.map Grid.ofRows
private theorem box17503_14_gram252_run0_eq : (box17503_14_gram244_right.bind (run row17503Orientation.signs 8 0x90a1a041403197a14381a94191a891a47483718387a184a1a081)) = box17503_14_gram252_run0 := by decide +kernel

private def box17503_14_gram252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram252_run0.bind (run row17503Orientation.signs 5 0x90a1a041403197a14381))).map Grid.toRows)
private def box17503_14_gram252_run8 : Option (Grid 11) := box17503_14_gram252_run8Rows.map Grid.ofRows
private theorem box17503_14_gram252_run8_eq : (box17503_14_gram252_run0.bind (run row17503Orientation.signs 5 0x90a1a041403197a14381)) = box17503_14_gram252_run8 := by decide +kernel

private theorem box17503_14_gram252_run : box17503_14_gram244_right.bind (run row17503Orientation.signs 13 0x90a1a041403197a14381a94191a891a47483718387a184a1a081) = box17503_14_gram252_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x90a1a041403197a14381a94191a891a47483718387a184a1a081 box17503_14_gram252_run0_eq (box17503_14_gram252_run8_eq)

private def box17503_14_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram252_run8 0 0 8 10 (-163680793849423) false).map Grid.toRows)
private def box17503_14_gram252_left : Option (Grid 11) := box17503_14_gram252_leftRows.map Grid.ofRows
private theorem box17503_14_gram252_left_eq : splitChild? row17503Orientation.signs box17503_14_gram252_run8 0 0 8 10 (-163680793849423) false = box17503_14_gram252_left := by decide +kernel

private def box17503_14_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram252_run8 0 0 8 10 (-163680793849423) true).map Grid.toRows)
private def box17503_14_gram252_right : Option (Grid 11) := box17503_14_gram252_rightRows.map Grid.ofRows
private theorem box17503_14_gram252_right_eq : splitChild? row17503Orientation.signs box17503_14_gram252_run8 0 0 8 10 (-163680793849423) true = box17503_14_gram252_right := by decide +kernel

private def box17503_14_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram252_left.bind (run row17503Orientation.signs 8 0x53a8a38597a174a195a853a891a8718387a1a381))).map Grid.toRows)
private def box17503_14_gram253_run0 : Option (Grid 11) := box17503_14_gram253_run0Rows.map Grid.ofRows
private theorem box17503_14_gram253_run0_eq : (box17503_14_gram252_left.bind (run row17503Orientation.signs 8 0x53a8a38597a174a195a853a891a8718387a1a381)) = box17503_14_gram253_run0 := by decide +kernel

private def box17503_14_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram253_run0.bind (run row17503Orientation.signs 2 0x53a8a385))).map Grid.toRows)
private def box17503_14_gram253_run8 : Option (Grid 11) := box17503_14_gram253_run8Rows.map Grid.ofRows
private theorem box17503_14_gram253_run8_eq : (box17503_14_gram253_run0.bind (run row17503Orientation.signs 2 0x53a8a385)) = box17503_14_gram253_run8 := by decide +kernel

private theorem box17503_14_gram253_run : box17503_14_gram252_left.bind (run row17503Orientation.signs 10 0x53a8a38597a174a195a853a891a8718387a1a381) = box17503_14_gram253_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x53a8a38597a174a195a853a891a8718387a1a381 box17503_14_gram253_run0_eq (box17503_14_gram253_run8_eq)

private def box17503_14_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram253_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram253_left : Option (Grid 11) := box17503_14_gram253_leftRows.map Grid.ofRows
private theorem box17503_14_gram253_left_eq : splitChild? row17503Orientation.signs box17503_14_gram253_run8 0 0 1 8 (140773561118213) false = box17503_14_gram253_left := by decide +kernel

private def box17503_14_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram253_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram253_right : Option (Grid 11) := box17503_14_gram253_rightRows.map Grid.ofRows
private theorem box17503_14_gram253_right_eq : splitChild? row17503Orientation.signs box17503_14_gram253_run8 0 0 1 8 (140773561118213) true = box17503_14_gram253_right := by decide +kernel

private def box17503_14_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram253_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381a04151a8518384a1a081908140818031))).map Grid.toRows)
private def box17503_14_gram254_run0 : Option (Grid 11) := box17503_14_gram254_run0Rows.map Grid.ofRows
private theorem box17503_14_gram254_run0_eq : (box17503_14_gram253_left.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381a04151a8518384a1a081908140818031)) = box17503_14_gram254_run0 := by decide +kernel

private def box17503_14_gram254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram254_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381))).map Grid.toRows)
private def box17503_14_gram254_run8 : Option (Grid 11) := box17503_14_gram254_run8Rows.map Grid.ofRows
private theorem box17503_14_gram254_run8_eq : (box17503_14_gram254_run0.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381)) = box17503_14_gram254_run8 := by decide +kernel

private def box17503_14_gram254_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram254_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27132107296427692a172512180))).map Grid.toRows)
private def box17503_14_gram254_run16 : Option (Grid 11) := box17503_14_gram254_run16Rows.map Grid.ofRows
private theorem box17503_14_gram254_run16_eq : (box17503_14_gram254_run8.bind (run row17503Orientation.signs 8 0x82a5a285824342a1a27132107296427692a172512180)) = box17503_14_gram254_run16 := by decide +kernel

private def box17503_14_gram254_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram254_run16.bind (run row17503Orientation.signs 3 0x82a5a2858243))).map Grid.toRows)
private def box17503_14_gram254_run24 : Option (Grid 11) := box17503_14_gram254_run24Rows.map Grid.ofRows
private theorem box17503_14_gram254_run24_eq : (box17503_14_gram254_run16.bind (run row17503Orientation.signs 3 0x82a5a2858243)) = box17503_14_gram254_run24 := by decide +kernel

private theorem box17503_14_gram254_run : box17503_14_gram253_left.bind (run row17503Orientation.signs 27 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381a04151a8518384a1a081908140818031) = box17503_14_gram254_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381a04151a8518384a1a081908140818031 box17503_14_gram254_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381 box17503_14_gram254_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x82a5a285824342a1a27132107296427692a172512180 box17503_14_gram254_run16_eq (box17503_14_gram254_run24_eq)))

def box17503_14_gram254 : Tree 11 := .close 27 0x82a5a285824342a1a27132107296427692a17251218064a9729692a142a021a0a98075a14381a04151a8518384a1a081908140818031
private theorem box17503_14_gram254_checked : box17503_14_gram254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram253_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram254_run (by decide +kernel)

private def box17503_14_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram253_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_14_gram255_run0 : Option (Grid 11) := box17503_14_gram255_run0Rows.map Grid.ofRows
private theorem box17503_14_gram255_run0_eq : (box17503_14_gram253_right.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3718387a1a981a3819381a08190818031)) = box17503_14_gram255_run0 := by decide +kernel

private def box17503_14_gram255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram255_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3))).map Grid.toRows)
private def box17503_14_gram255_run8 : Option (Grid 11) := box17503_14_gram255_run8Rows.map Grid.ofRows
private theorem box17503_14_gram255_run8_eq : (box17503_14_gram255_run0.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3)) = box17503_14_gram255_run8 := by decide +kernel

private def box17503_14_gram255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram255_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381))).map Grid.toRows)
private def box17503_14_gram255_run16 : Option (Grid 11) := box17503_14_gram255_run16Rows.map Grid.ofRows
private theorem box17503_14_gram255_run16_eq : (box17503_14_gram255_run8.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381)) = box17503_14_gram255_run16 := by decide +kernel

private def box17503_14_gram255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram255_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210))).map Grid.toRows)
private def box17503_14_gram255_run24 : Option (Grid 11) := box17503_14_gram255_run24Rows.map Grid.ofRows
private theorem box17503_14_gram255_run24_eq : (box17503_14_gram255_run16.bind (run row17503Orientation.signs 8 0x312021a932a8927682a5a28592a1a2717251823121803210)) = box17503_14_gram255_run24 := by decide +kernel

private def box17503_14_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram255_run24.bind (run row17503Orientation.signs 4 0x312021a932a89276))).map Grid.toRows)
private def box17503_14_gram255_run32 : Option (Grid 11) := box17503_14_gram255_run32Rows.map Grid.ofRows
private theorem box17503_14_gram255_run32_eq : (box17503_14_gram255_run24.bind (run row17503Orientation.signs 4 0x312021a932a89276)) = box17503_14_gram255_run32 := by decide +kernel

private theorem box17503_14_gram255_run : box17503_14_gram253_right.bind (run row17503Orientation.signs 36 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3718387a1a981a3819381a08190818031) = box17503_14_gram255_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3718387a1a981a3819381a08190818031 box17503_14_gram255_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3 box17503_14_gram255_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381 box17503_14_gram255_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a932a8927682a5a28592a1a2717251823121803210 box17503_14_gram255_run24_eq (box17503_14_gram255_run32_eq))))

def box17503_14_gram255 : Tree 11 := .close 36 0x312021a932a8927682a5a28592a1a2717251823121803210a3985198729695a397a175a192a19381a94121a091a851a8a3985198a09895a3718387a1a981a3819381a08190818031
private theorem box17503_14_gram255_checked : box17503_14_gram255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram253_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram255_run (by decide +kernel)

def box17503_14_gram253 : Tree 11 := .split 10 0x53a8a38597a174a195a853a891a8718387a1a381 1 8 (140773561118213) box17503_14_gram254 box17503_14_gram255
private theorem box17503_14_gram253_checked : box17503_14_gram253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram252_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram253_run box17503_14_gram253_left_eq box17503_14_gram253_right_eq box17503_14_gram254_checked box17503_14_gram255_checked

private def box17503_14_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram252_right.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_14_gram256_run0 : Option (Grid 11) := box17503_14_gram256_run0Rows.map Grid.ofRows
private theorem box17503_14_gram256_run0_eq : (box17503_14_gram252_right.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_14_gram256_run0 := by decide +kernel

private theorem box17503_14_gram256_run : box17503_14_gram252_right.bind (run row17503Orientation.signs 1 0x95a8) = box17503_14_gram256_run0 :=
  box17503_14_gram256_run0_eq

private def box17503_14_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram256_run0 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram256_left : Option (Grid 11) := box17503_14_gram256_leftRows.map Grid.ofRows
private theorem box17503_14_gram256_left_eq : splitChild? row17503Orientation.signs box17503_14_gram256_run0 0 0 1 8 (140773561118213) false = box17503_14_gram256_left := by decide +kernel

private def box17503_14_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram256_run0 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram256_right : Option (Grid 11) := box17503_14_gram256_rightRows.map Grid.ofRows
private theorem box17503_14_gram256_right_eq : splitChild? row17503Orientation.signs box17503_14_gram256_run0 0 0 1 8 (140773561118213) true = box17503_14_gram256_right := by decide +kernel

private def box17503_14_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram256_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a14381a081a03153a884a1a38190818031))).map Grid.toRows)
private def box17503_14_gram257_run0 : Option (Grid 11) := box17503_14_gram257_run0Rows.map Grid.ofRows
private theorem box17503_14_gram257_run0_eq : (box17503_14_gram256_left.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a14381a081a03153a884a1a38190818031)) = box17503_14_gram257_run0 := by decide +kernel

private def box17503_14_gram257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram257_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a1))).map Grid.toRows)
private def box17503_14_gram257_run8 : Option (Grid 11) := box17503_14_gram257_run8Rows.map Grid.ofRows
private theorem box17503_14_gram257_run8_eq : (box17503_14_gram257_run0.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a1)) = box17503_14_gram257_run8 := by decide +kernel

private def box17503_14_gram257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram257_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a0))).map Grid.toRows)
private def box17503_14_gram257_run16 : Option (Grid 11) := box17503_14_gram257_run16Rows.map Grid.ofRows
private theorem box17503_14_gram257_run16_eq : (box17503_14_gram257_run8.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a0)) = box17503_14_gram257_run16 := by decide +kernel

private def box17503_14_gram257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram257_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1))).map Grid.toRows)
private def box17503_14_gram257_run24 : Option (Grid 11) := box17503_14_gram257_run24Rows.map Grid.ofRows
private theorem box17503_14_gram257_run24_eq : (box17503_14_gram257_run16.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1)) = box17503_14_gram257_run24 := by decide +kernel

private def box17503_14_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram257_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280))).map Grid.toRows)
private def box17503_14_gram257_run32 : Option (Grid 11) := box17503_14_gram257_run32Rows.map Grid.ofRows
private theorem box17503_14_gram257_run32_eq : (box17503_14_gram257_run24.bind (run row17503Orientation.signs 8 0x4296927664536592637292a172a132814280)) = box17503_14_gram257_run32 := by decide +kernel

private def box17503_14_gram257_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram257_run32.bind (run row17503Orientation.signs 1 0x4296))).map Grid.toRows)
private def box17503_14_gram257_run40 : Option (Grid 11) := box17503_14_gram257_run40Rows.map Grid.ofRows
private theorem box17503_14_gram257_run40_eq : (box17503_14_gram257_run32.bind (run row17503Orientation.signs 1 0x4296)) = box17503_14_gram257_run40 := by decide +kernel

private theorem box17503_14_gram257_run : box17503_14_gram256_left.bind (run row17503Orientation.signs 41 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a14381a081a03153a884a1a38190818031) = box17503_14_gram257_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a14381a081a03153a884a1a38190818031 box17503_14_gram257_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a1 box17503_14_gram257_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a0 box17503_14_gram257_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1 box17503_14_gram257_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x4296927664536592637292a172a132814280 box17503_14_gram257_run32_eq (box17503_14_gram257_run40_eq)))))

def box17503_14_gram257 : Tree 11 := .close 41 0x4296927664536592637292a172a132814280218032107296927682a5a28592a142a1a251725182a0218075a154a1a25182a042a021a0a980958051a850a8518340a14381a081a03153a884a1a38190818031
private theorem box17503_14_gram257_checked : box17503_14_gram257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram256_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram257_run (by decide +kernel)

private def box17503_14_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram256_right.bind (run row17503Orientation.signs 8 0x5183a0414031438153a891a851a8718387a184a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram258_run0 : Option (Grid 11) := box17503_14_gram258_run0Rows.map Grid.ofRows
private theorem box17503_14_gram258_run0_eq : (box17503_14_gram256_right.bind (run row17503Orientation.signs 8 0x5183a0414031438153a891a851a8718387a184a1a381a0818031)) = box17503_14_gram258_run0 := by decide +kernel

private def box17503_14_gram258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram258_run0.bind (run row17503Orientation.signs 5 0x5183a0414031438153a8))).map Grid.toRows)
private def box17503_14_gram258_run8 : Option (Grid 11) := box17503_14_gram258_run8Rows.map Grid.ofRows
private theorem box17503_14_gram258_run8_eq : (box17503_14_gram258_run0.bind (run row17503Orientation.signs 5 0x5183a0414031438153a8)) = box17503_14_gram258_run8 := by decide +kernel

private theorem box17503_14_gram258_run : box17503_14_gram256_right.bind (run row17503Orientation.signs 13 0x5183a0414031438153a891a851a8718387a184a1a381a0818031) = box17503_14_gram258_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5183a0414031438153a891a851a8718387a184a1a381a0818031 box17503_14_gram258_run0_eq (box17503_14_gram258_run8_eq)

private def box17503_14_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram258_run8 0 0 1 10 (95875114386181) false).map Grid.toRows)
private def box17503_14_gram258_left : Option (Grid 11) := box17503_14_gram258_leftRows.map Grid.ofRows
private theorem box17503_14_gram258_left_eq : splitChild? row17503Orientation.signs box17503_14_gram258_run8 0 0 1 10 (95875114386181) false = box17503_14_gram258_left := by decide +kernel

private def box17503_14_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram258_run8 0 0 1 10 (95875114386181) true).map Grid.toRows)
private def box17503_14_gram258_right : Option (Grid 11) := box17503_14_gram258_rightRows.map Grid.ofRows
private theorem box17503_14_gram258_right_eq : splitChild? row17503Orientation.signs box17503_14_gram258_run8 0 0 1 10 (95875114386181) true = box17503_14_gram258_right := by decide +kernel

private def box17503_14_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram258_left.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a184a174a192a140a1a081a941a04121a0))).map Grid.toRows)
private def box17503_14_gram259_run0 : Option (Grid 11) := box17503_14_gram259_run0Rows.map Grid.ofRows
private theorem box17503_14_gram259_run0_eq : (box17503_14_gram258_left.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a184a174a192a140a1a081a941a04121a0)) = box17503_14_gram259_run0 := by decide +kernel

private def box17503_14_gram259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram259_run0.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a1))).map Grid.toRows)
private def box17503_14_gram259_run8 : Option (Grid 11) := box17503_14_gram259_run8Rows.map Grid.ofRows
private theorem box17503_14_gram259_run8_eq : (box17503_14_gram259_run0.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a1)) = box17503_14_gram259_run8 := by decide +kernel

private def box17503_14_gram259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram259_run8.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a0))).map Grid.toRows)
private def box17503_14_gram259_run16 : Option (Grid 11) := box17503_14_gram259_run16Rows.map Grid.ofRows
private theorem box17503_14_gram259_run16_eq : (box17503_14_gram259_run8.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a0)) = box17503_14_gram259_run16 := by decide +kernel

private def box17503_14_gram259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram259_run16.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a8))).map Grid.toRows)
private def box17503_14_gram259_run24 : Option (Grid 11) := box17503_14_gram259_run24Rows.map Grid.ofRows
private theorem box17503_14_gram259_run24_eq : (box17503_14_gram259_run16.bind (run row17503Orientation.signs 8 0x927672a5a285824375a192a1a271a25175212180321051a8)) = box17503_14_gram259_run24 := by decide +kernel

private def box17503_14_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram259_run24.bind (run row17503Orientation.signs 4 0x927672a5a2858243))).map Grid.toRows)
private def box17503_14_gram259_run32 : Option (Grid 11) := box17503_14_gram259_run32Rows.map Grid.ofRows
private theorem box17503_14_gram259_run32_eq : (box17503_14_gram259_run24.bind (run row17503Orientation.signs 4 0x927672a5a2858243)) = box17503_14_gram259_run32 := by decide +kernel

private theorem box17503_14_gram259_run : box17503_14_gram258_left.bind (run row17503Orientation.signs 36 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a184a174a192a140a1a081a941a04121a0) = box17503_14_gram259_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a184a174a192a140a1a081a941a04121a0 box17503_14_gram259_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a1 box17503_14_gram259_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a0 box17503_14_gram259_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927672a5a285824375a192a1a271a25175212180321051a8 box17503_14_gram259_run24_eq (box17503_14_gram259_run32_eq))))

def box17503_14_gram259 : Tree 11 := .close 36 0x927672a5a285824375a192a1a271a25175212180321051a87296427692a142a14381a251725142a021a0512051a850a864a7729697a175a184a174a192a140a1a081a941a04121a0
private theorem box17503_14_gram259_checked : box17503_14_gram259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram258_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram259_run (by decide +kernel)

private def box17503_14_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram258_right.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a851a891a451a4718387a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram260_run0 : Option (Grid 11) := box17503_14_gram260_run0Rows.map Grid.ofRows
private theorem box17503_14_gram260_run0_eq : (box17503_14_gram258_right.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a851a891a451a4718387a184a1a381a081)) = box17503_14_gram260_run0 := by decide +kernel

private def box17503_14_gram260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram260_run0.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a8))).map Grid.toRows)
private def box17503_14_gram260_run8 : Option (Grid 11) := box17503_14_gram260_run8Rows.map Grid.ofRows
private theorem box17503_14_gram260_run8_eq : (box17503_14_gram260_run0.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a8)) = box17503_14_gram260_run8 := by decide +kernel

private def box17503_14_gram260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram260_run8.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a1))).map Grid.toRows)
private def box17503_14_gram260_run16 : Option (Grid 11) := box17503_14_gram260_run16Rows.map Grid.ofRows
private theorem box17503_14_gram260_run16_eq : (box17503_14_gram260_run8.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a1)) = box17503_14_gram260_run16 := by decide +kernel

private def box17503_14_gram260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram260_run16.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a25172518231))).map Grid.toRows)
private def box17503_14_gram260_run24 : Option (Grid 11) := box17503_14_gram260_run24Rows.map Grid.ofRows
private theorem box17503_14_gram260_run24_eq : (box17503_14_gram260_run16.bind (run row17503Orientation.signs 8 0x321032a821a721877296927682a5a28592a1a271a25172518231)) = box17503_14_gram260_run24 := by decide +kernel

private def box17503_14_gram260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram260_run24.bind (run row17503Orientation.signs 5 0x321032a821a721877296))).map Grid.toRows)
private def box17503_14_gram260_run32 : Option (Grid 11) := box17503_14_gram260_run32Rows.map Grid.ofRows
private theorem box17503_14_gram260_run32_eq : (box17503_14_gram260_run24.bind (run row17503Orientation.signs 5 0x321032a821a721877296)) = box17503_14_gram260_run32 := by decide +kernel

private theorem box17503_14_gram260_run : box17503_14_gram258_right.bind (run row17503Orientation.signs 37 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a851a891a451a4718387a184a1a381a081) = box17503_14_gram260_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a851a891a451a4718387a184a1a381a081 box17503_14_gram260_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a8 box17503_14_gram260_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a1 box17503_14_gram260_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a821a721877296927682a5a28592a1a271a25172518231 box17503_14_gram260_run24_eq (box17503_14_gram260_run32_eq))))

def box17503_14_gram260 : Tree 11 := .close 37 0x321032a821a721877296927682a5a28592a1a271a251725182312180321051987296954397a175a154a192a193814381a371a94121a053a891a851a891a451a4718387a184a1a381a081
private theorem box17503_14_gram260_checked : box17503_14_gram260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram258_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram260_run (by decide +kernel)

def box17503_14_gram258 : Tree 11 := .split 13 0x5183a0414031438153a891a851a8718387a184a1a381a0818031 1 10 (95875114386181) box17503_14_gram259 box17503_14_gram260
private theorem box17503_14_gram258_checked : box17503_14_gram258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram256_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram258_run box17503_14_gram258_left_eq box17503_14_gram258_right_eq box17503_14_gram259_checked box17503_14_gram260_checked

def box17503_14_gram256 : Tree 11 := .split 1 0x95a8 1 8 (140773561118213) box17503_14_gram257 box17503_14_gram258
private theorem box17503_14_gram256_checked : box17503_14_gram256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram252_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram256_run box17503_14_gram256_left_eq box17503_14_gram256_right_eq box17503_14_gram257_checked box17503_14_gram258_checked

def box17503_14_gram252 : Tree 11 := .split 13 0x90a1a041403197a14381a94191a891a47483718387a184a1a081 8 10 (-163680793849423) box17503_14_gram253 box17503_14_gram256
private theorem box17503_14_gram252_checked : box17503_14_gram252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram244_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram252_run box17503_14_gram252_left_eq box17503_14_gram252_right_eq box17503_14_gram253_checked box17503_14_gram256_checked

def box17503_14_gram244 : Tree 11 := .split 3 0x438190414081 1 10 (89710961707705) box17503_14_gram245 box17503_14_gram252
private theorem box17503_14_gram244_checked : box17503_14_gram244.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram228_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram244_run box17503_14_gram244_left_eq box17503_14_gram244_right_eq box17503_14_gram245_checked box17503_14_gram252_checked

def box17503_14_gram228 : Tree 11 := .split 2 0xa28582a5 1 8 (128795131357800) box17503_14_gram229 box17503_14_gram244
theorem box17503_14_gram228_checked : box17503_14_gram228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram212_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram228_run box17503_14_gram228_left_eq box17503_14_gram228_right_eq box17503_14_gram229_checked box17503_14_gram244_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
