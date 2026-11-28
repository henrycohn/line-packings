module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram1249_run : box17503_9_gram1248_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1248_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1248_left

private def box17503_9_gram1249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1248_left 0 0 8 10 (-60200535394216) false).map Grid.toRows)
private def box17503_9_gram1249_left : Option (Grid 11) := box17503_9_gram1249_leftRows.map Grid.ofRows
private theorem box17503_9_gram1249_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1248_left 0 0 8 10 (-60200535394216) false = box17503_9_gram1249_left := by decide +kernel

private def box17503_9_gram1249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1248_left 0 0 8 10 (-60200535394216) true).map Grid.toRows)
private def box17503_9_gram1249_right : Option (Grid 11) := box17503_9_gram1249_rightRows.map Grid.ofRows
private theorem box17503_9_gram1249_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1248_left 0 0 8 10 (-60200535394216) true = box17503_9_gram1249_right := by decide +kernel

private def box17503_9_gram1250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1249_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_9_gram1250_run0 : Option (Grid 11) := box17503_9_gram1250_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1250_run0_eq : (box17503_9_gram1249_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_9_gram1250_run0 := by decide +kernel

private theorem box17503_9_gram1250_run : box17503_9_gram1249_left.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_9_gram1250_run0 :=
  box17503_9_gram1250_run0_eq

private def box17503_9_gram1250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1250_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1250_left : Option (Grid 11) := box17503_9_gram1250_leftRows.map Grid.ofRows
private theorem box17503_9_gram1250_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1250_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1250_left := by decide +kernel

private def box17503_9_gram1250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1250_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1250_right : Option (Grid 11) := box17503_9_gram1250_rightRows.map Grid.ofRows
private theorem box17503_9_gram1250_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1250_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1250_right := by decide +kernel

private def box17503_9_gram1251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1250_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1251_run0 : Option (Grid 11) := box17503_9_gram1251_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1251_run0_eq : (box17503_9_gram1250_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a381a0818031)) = box17503_9_gram1251_run0 := by decide +kernel

private def box17503_9_gram1251_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1251_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a1))).map Grid.toRows)
private def box17503_9_gram1251_run8 : Option (Grid 11) := box17503_9_gram1251_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1251_run8_eq : (box17503_9_gram1251_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a1)) = box17503_9_gram1251_run8 := by decide +kernel

private def box17503_9_gram1251_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1251_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a8a285a94382a0))).map Grid.toRows)
private def box17503_9_gram1251_run16 : Option (Grid 11) := box17503_9_gram1251_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1251_run16_eq : (box17503_9_gram1251_run8.bind (run row17503Orientation.signs 8 0xa28582a0a28582a093a8a285a94382a0)) = box17503_9_gram1251_run16 := by decide +kernel

private theorem box17503_9_gram1251_run : box17503_9_gram1250_left.bind (run row17503Orientation.signs 24 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a381a0818031) = box17503_9_gram1251_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a381a0818031 box17503_9_gram1251_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a1 box17503_9_gram1251_run8_eq (box17503_9_gram1251_run16_eq))

private def box17503_9_gram1251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1251_run16 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1251_left : Option (Grid 11) := box17503_9_gram1251_leftRows.map Grid.ofRows
private theorem box17503_9_gram1251_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1251_run16 0 0 1 10 (129358459992259) false = box17503_9_gram1251_left := by decide +kernel

private def box17503_9_gram1251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1251_run16 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1251_right : Option (Grid 11) := box17503_9_gram1251_rightRows.map Grid.ofRows
private theorem box17503_9_gram1251_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1251_run16 0 0 1 10 (129358459992259) true = box17503_9_gram1251_right := by decide +kernel

private def box17503_9_gram1252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1251_left.bind (run row17503Orientation.signs 8 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a1438182a093a851a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1252_run0 : Option (Grid 11) := box17503_9_gram1252_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1252_run0_eq : (box17503_9_gram1251_left.bind (run row17503Orientation.signs 8 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a1438182a093a851a8918487a384a1a381a081)) = box17503_9_gram1252_run0 := by decide +kernel

private def box17503_9_gram1252_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1252_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a14381))).map Grid.toRows)
private def box17503_9_gram1252_run8 : Option (Grid 11) := box17503_9_gram1252_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1252_run8_eq : (box17503_9_gram1252_run0.bind (run row17503Orientation.signs 8 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a14381)) = box17503_9_gram1252_run8 := by decide +kernel

private def box17503_9_gram1252_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1252_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a29892768295a2859285a943725182a021a0))).map Grid.toRows)
private def box17503_9_gram1252_run16 : Option (Grid 11) := box17503_9_gram1252_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1252_run16_eq : (box17503_9_gram1252_run8.bind (run row17503Orientation.signs 8 0x321032a921a9a29892768295a2859285a943725182a021a0)) = box17503_9_gram1252_run16 := by decide +kernel

private def box17503_9_gram1252_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1252_run16.bind (run row17503Orientation.signs 4 0x321032a921a9a298))).map Grid.toRows)
private def box17503_9_gram1252_run24 : Option (Grid 11) := box17503_9_gram1252_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1252_run24_eq : (box17503_9_gram1252_run16.bind (run row17503Orientation.signs 4 0x321032a921a9a298)) = box17503_9_gram1252_run24 := by decide +kernel

private theorem box17503_9_gram1252_run : box17503_9_gram1251_left.bind (run row17503Orientation.signs 28 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a1438182a093a851a8918487a384a1a381a081) = box17503_9_gram1252_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a1438182a093a851a8918487a384a1a381a081 box17503_9_gram1252_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a14381 box17503_9_gram1252_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a921a9a29892768295a2859285a943725182a021a0 box17503_9_gram1252_run16_eq (box17503_9_gram1252_run24_eq)))

def box17503_9_gram1252 : Tree 11 := .close 28 0x321032a921a9a29892768295a2859285a943725182a021a097a895a893a8a285a94387a175a1438182a093a851a8918487a384a1a381a081
private theorem box17503_9_gram1252_checked : box17503_9_gram1252.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1251_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1252_run (by decide +kernel)

private def box17503_9_gram1253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1251_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a851a850a891a4a94384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1253_run0 : Option (Grid 11) := box17503_9_gram1253_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1253_run0_eq : (box17503_9_gram1251_right.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a851a850a891a4a94384a140a1a381a081)) = box17503_9_gram1253_run0 := by decide +kernel

private def box17503_9_gram1253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1253_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a8))).map Grid.toRows)
private def box17503_9_gram1253_run8 : Option (Grid 11) := box17503_9_gram1253_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1253_run8_eq : (box17503_9_gram1253_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a8)) = box17503_9_gram1253_run8 := by decide +kernel

private def box17503_9_gram1253_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1253_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a94390439052))).map Grid.toRows)
private def box17503_9_gram1253_run16 : Option (Grid 11) := box17503_9_gram1253_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1253_run16_eq : (box17503_9_gram1253_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a94390439052)) = box17503_9_gram1253_run16 := by decide +kernel

private def box17503_9_gram1253_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1253_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180))).map Grid.toRows)
private def box17503_9_gram1253_run24 : Option (Grid 11) := box17503_9_gram1253_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1253_run24_eq : (box17503_9_gram1253_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180)) = box17503_9_gram1253_run24 := by decide +kernel

private def box17503_9_gram1253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1253_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295))).map Grid.toRows)
private def box17503_9_gram1253_run32 : Option (Grid 11) := box17503_9_gram1253_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1253_run32_eq : (box17503_9_gram1253_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295)) = box17503_9_gram1253_run32 := by decide +kernel

private def box17503_9_gram1253_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1253_run32.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941))).map Grid.toRows)
private def box17503_9_gram1253_run40 : Option (Grid 11) := box17503_9_gram1253_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1253_run40_eq : (box17503_9_gram1253_run32.bind (run row17503Orientation.signs 8 0x8094409390a2905292a14381a251a941)) = box17503_9_gram1253_run40 := by decide +kernel

private theorem box17503_9_gram1253_run : box17503_9_gram1251_right.bind (run row17503Orientation.signs 48 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a851a850a891a4a94384a140a1a381a081) = box17503_9_gram1253_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a851a850a891a4a94384a140a1a381a081 box17503_9_gram1253_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a8 box17503_9_gram1253_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a94390439052 box17503_9_gram1253_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180 box17503_9_gram1253_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295 box17503_9_gram1253_run32_eq (box17503_9_gram1253_run40_eq)))))

def box17503_9_gram1253 : Tree 11 := .close 48 0x8094409390a2905292a14381a251a941a04121a08490a280918093a840988295a285918490849052a941a04184909180913095a8409882959285a9439043905295a893a89285a943438182a095a893a851a850a891a4a94384a140a1a381a081
private theorem box17503_9_gram1253_checked : box17503_9_gram1253.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1251_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1253_run (by decide +kernel)

def box17503_9_gram1251 : Tree 11 := .split 24 0xa28582a0a28582a093a8a285a94382a093a8a285a94382a093a8a943954354a14381a25153a851a884a1a381a0818031 1 10 (129358459992259) box17503_9_gram1252 box17503_9_gram1253
private theorem box17503_9_gram1251_checked : box17503_9_gram1251.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1250_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1251_run box17503_9_gram1251_left_eq box17503_9_gram1251_right_eq box17503_9_gram1252_checked box17503_9_gram1253_checked

private def box17503_9_gram1254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1250_right.bind (run row17503Orientation.signs 8 0x954354a193814381503153a851a8a3818031))).map Grid.toRows)
private def box17503_9_gram1254_run0 : Option (Grid 11) := box17503_9_gram1254_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1254_run0_eq : (box17503_9_gram1250_right.bind (run row17503Orientation.signs 8 0x954354a193814381503153a851a8a3818031)) = box17503_9_gram1254_run0 := by decide +kernel

private def box17503_9_gram1254_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1254_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_9_gram1254_run8 : Option (Grid 11) := box17503_9_gram1254_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1254_run8_eq : (box17503_9_gram1254_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_9_gram1254_run8 := by decide +kernel

private theorem box17503_9_gram1254_run : box17503_9_gram1250_right.bind (run row17503Orientation.signs 9 0x954354a193814381503153a851a8a3818031) = box17503_9_gram1254_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a193814381503153a851a8a3818031 box17503_9_gram1254_run0_eq (box17503_9_gram1254_run8_eq)

private def box17503_9_gram1254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1254_run8 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1254_left : Option (Grid 11) := box17503_9_gram1254_leftRows.map Grid.ofRows
private theorem box17503_9_gram1254_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1254_run8 0 0 1 10 (129358459992259) false = box17503_9_gram1254_left := by decide +kernel

private def box17503_9_gram1254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1254_run8 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1254_right : Option (Grid 11) := box17503_9_gram1254_rightRows.map Grid.ofRows
private theorem box17503_9_gram1254_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1254_run8 0 0 1 10 (129358459992259) true = box17503_9_gram1254_right := by decide +kernel

private def box17503_9_gram1255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1254_left.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251215093a851a850a884a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1255_run0 : Option (Grid 11) := box17503_9_gram1255_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1255_run0_eq : (box17503_9_gram1254_left.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251215093a851a850a884a1a381a081a941)) = box17503_9_gram1255_run0 := by decide +kernel

private def box17503_9_gram1255_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1255_run0.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251))).map Grid.toRows)
private def box17503_9_gram1255_run8 : Option (Grid 11) := box17503_9_gram1255_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1255_run8_eq : (box17503_9_gram1255_run0.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251)) = box17503_9_gram1255_run8 := by decide +kernel

private def box17503_9_gram1255_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1255_run8.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a251))).map Grid.toRows)
private def box17503_9_gram1255_run16 : Option (Grid 11) := box17503_9_gram1255_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1255_run16_eq : (box17503_9_gram1255_run8.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a251)) = box17503_9_gram1255_run16 := by decide +kernel

private def box17503_9_gram1255_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1255_run16.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295))).map Grid.toRows)
private def box17503_9_gram1255_run24 : Option (Grid 11) := box17503_9_gram1255_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1255_run24_eq : (box17503_9_gram1255_run16.bind (run row17503Orientation.signs 8 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295)) = box17503_9_gram1255_run24 := by decide +kernel

private def box17503_9_gram1255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1255_run24.bind (run row17503Orientation.signs 6 0x8295a28592a1a25121a095a8))).map Grid.toRows)
private def box17503_9_gram1255_run32 : Option (Grid 11) := box17503_9_gram1255_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1255_run32_eq : (box17503_9_gram1255_run24.bind (run row17503Orientation.signs 6 0x8295a28592a1a25121a095a8)) = box17503_9_gram1255_run32 := by decide +kernel

private theorem box17503_9_gram1255_run : box17503_9_gram1254_left.bind (run row17503Orientation.signs 38 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251215093a851a850a884a1a381a081a941) = box17503_9_gram1255_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251215093a851a850a884a1a381a081a941 box17503_9_gram1255_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251 box17503_9_gram1255_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a251 box17503_9_gram1255_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295 box17503_9_gram1255_run24_eq (box17503_9_gram1255_run32_eq))))

private def box17503_9_gram1255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1255_run32 0 0 8 10 (-66487619448584) false).map Grid.toRows)
private def box17503_9_gram1255_left : Option (Grid 11) := box17503_9_gram1255_leftRows.map Grid.ofRows
private theorem box17503_9_gram1255_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1255_run32 0 0 8 10 (-66487619448584) false = box17503_9_gram1255_left := by decide +kernel

private def box17503_9_gram1255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1255_run32 0 0 8 10 (-66487619448584) true).map Grid.toRows)
private def box17503_9_gram1255_right : Option (Grid 11) := box17503_9_gram1255_rightRows.map Grid.ofRows
private theorem box17503_9_gram1255_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1255_run32 0 0 8 10 (-66487619448584) true = box17503_9_gram1255_right := by decide +kernel

private def box17503_9_gram1256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1255_left.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a850a8a285a94340a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1256_run0 : Option (Grid 11) := box17503_9_gram1256_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1256_run0_eq : (box17503_9_gram1255_left.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a850a8a285a94340a1a381a081a25121a0)) = box17503_9_gram1256_run0 := by decide +kernel

private def box17503_9_gram1256_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1256_run0.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a8))).map Grid.toRows)
private def box17503_9_gram1256_run8 : Option (Grid 11) := box17503_9_gram1256_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1256_run8_eq : (box17503_9_gram1256_run0.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a8)) = box17503_9_gram1256_run8 := by decide +kernel

private def box17503_9_gram1256_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1256_run8.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a1))).map Grid.toRows)
private def box17503_9_gram1256_run16 : Option (Grid 11) := box17503_9_gram1256_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1256_run16_eq : (box17503_9_gram1256_run8.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a1)) = box17503_9_gram1256_run16 := by decide +kernel

private def box17503_9_gram1256_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1256_run16.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130))).map Grid.toRows)
private def box17503_9_gram1256_run24 : Option (Grid 11) := box17503_9_gram1256_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1256_run24_eq : (box17503_9_gram1256_run16.bind (run row17503Orientation.signs 8 0x84208410421082a94098a943905292a14351a251425150212130)) = box17503_9_gram1256_run24 := by decide +kernel

private def box17503_9_gram1256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1256_run24.bind (run row17503Orientation.signs 5 0x84208410421082a94098))).map Grid.toRows)
private def box17503_9_gram1256_run32 : Option (Grid 11) := box17503_9_gram1256_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1256_run32_eq : (box17503_9_gram1256_run24.bind (run row17503Orientation.signs 5 0x84208410421082a94098)) = box17503_9_gram1256_run32 := by decide +kernel

private theorem box17503_9_gram1256_run : box17503_9_gram1255_left.bind (run row17503Orientation.signs 37 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a850a8a285a94340a1a381a081a25121a0) = box17503_9_gram1256_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a850a8a285a94340a1a381a081a25121a0 box17503_9_gram1256_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a8 box17503_9_gram1256_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a1 box17503_9_gram1256_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x84208410421082a94098a943905292a14351a251425150212130 box17503_9_gram1256_run24_eq (box17503_9_gram1256_run32_eq))))

def box17503_9_gram1256 : Tree 11 := .close 37 0x84208410421082a94098a943905292a14351a251425150212130321095a893a832a882a58295a94354a14351a25121a095a893a853a891a851a850a8a285a94340a1a381a081a25121a0
private theorem box17503_9_gram1256_checked : box17503_9_gram1256.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1255_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1256_run (by decide +kernel)

private def box17503_9_gram1257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1255_right.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8a285a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1257_run0 : Option (Grid 11) := box17503_9_gram1257_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1257_run0_eq : (box17503_9_gram1255_right.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8a285a94384a140a1a381a081a25121a0)) = box17503_9_gram1257_run0 := by decide +kernel

private def box17503_9_gram1257_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1257_run0.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8))).map Grid.toRows)
private def box17503_9_gram1257_run8 : Option (Grid 11) := box17503_9_gram1257_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1257_run8_eq : (box17503_9_gram1257_run0.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8)) = box17503_9_gram1257_run8 := by decide +kernel

private def box17503_9_gram1257_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1257_run8.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a1))).map Grid.toRows)
private def box17503_9_gram1257_run16 : Option (Grid 11) := box17503_9_gram1257_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1257_run16_eq : (box17503_9_gram1257_run8.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a1)) = box17503_9_gram1257_run16 := by decide +kernel

private def box17503_9_gram1257_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1257_run16.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a8))).map Grid.toRows)
private def box17503_9_gram1257_run24 : Option (Grid 11) := box17503_9_gram1257_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1257_run24_eq : (box17503_9_gram1257_run16.bind (run row17503Orientation.signs 8 0x80944093905292a15021a280918091302130321095a8)) = box17503_9_gram1257_run24 := by decide +kernel

private def box17503_9_gram1257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1257_run24.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_9_gram1257_run32 : Option (Grid 11) := box17503_9_gram1257_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1257_run32_eq : (box17503_9_gram1257_run24.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_9_gram1257_run32 := by decide +kernel

private theorem box17503_9_gram1257_run : box17503_9_gram1255_right.bind (run row17503Orientation.signs 35 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8a285a94384a140a1a381a081a25121a0) = box17503_9_gram1257_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8a285a94384a140a1a381a081a25121a0 box17503_9_gram1257_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8 box17503_9_gram1257_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a1 box17503_9_gram1257_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a15021a280918091302130321095a8 box17503_9_gram1257_run24_eq (box17503_9_gram1257_run32_eq))))

def box17503_9_gram1257 : Tree 11 := .close 35 0x80944093905292a15021a280918091302130321095a893a832a850988295a9439043905292a14381a251502182a021a095a893a851a8a285a94384a140a1a381a081a25121a0
private theorem box17503_9_gram1257_checked : box17503_9_gram1257.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1255_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1257_run (by decide +kernel)

def box17503_9_gram1255 : Tree 11 := .split 38 0x8295a28592a1a25121a095a893a88295a285a94392a195a893a88295a94392a1a25121a095a893a8a943a25121a0a25121a093a8a94354a14381a251215093a851a850a884a1a381a081a941 8 10 (-66487619448584) box17503_9_gram1256 box17503_9_gram1257
private theorem box17503_9_gram1255_checked : box17503_9_gram1255.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1254_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1255_run box17503_9_gram1255_left_eq box17503_9_gram1255_right_eq box17503_9_gram1256_checked box17503_9_gram1257_checked

private def box17503_9_gram1258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1254_right.bind (run row17503Orientation.signs 8 0x829595a893a854a192a14381a251a941215091a851a850a891a451a484a1a381a081))).map Grid.toRows)
private def box17503_9_gram1258_run0 : Option (Grid 11) := box17503_9_gram1258_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1258_run0_eq : (box17503_9_gram1254_right.bind (run row17503Orientation.signs 8 0x829595a893a854a192a14381a251a941215091a851a850a891a451a484a1a381a081)) = box17503_9_gram1258_run0 := by decide +kernel

private def box17503_9_gram1258_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1258_run0.bind (run row17503Orientation.signs 8 0x829595a893a854a192a14381a251a9412150))).map Grid.toRows)
private def box17503_9_gram1258_run8 : Option (Grid 11) := box17503_9_gram1258_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1258_run8_eq : (box17503_9_gram1258_run0.bind (run row17503Orientation.signs 8 0x829595a893a854a192a14381a251a9412150)) = box17503_9_gram1258_run8 := by decide +kernel

private def box17503_9_gram1258_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1258_run8.bind (run row17503Orientation.signs 1 0x8295))).map Grid.toRows)
private def box17503_9_gram1258_run16 : Option (Grid 11) := box17503_9_gram1258_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1258_run16_eq : (box17503_9_gram1258_run8.bind (run row17503Orientation.signs 1 0x8295)) = box17503_9_gram1258_run16 := by decide +kernel

private theorem box17503_9_gram1258_run : box17503_9_gram1254_right.bind (run row17503Orientation.signs 17 0x829595a893a854a192a14381a251a941215091a851a850a891a451a484a1a381a081) = box17503_9_gram1258_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x829595a893a854a192a14381a251a941215091a851a850a891a451a484a1a381a081 box17503_9_gram1258_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x829595a893a854a192a14381a251a9412150 box17503_9_gram1258_run8_eq (box17503_9_gram1258_run16_eq))

private def box17503_9_gram1258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1258_run16 0 0 8 10 (-66487619448584) false).map Grid.toRows)
private def box17503_9_gram1258_left : Option (Grid 11) := box17503_9_gram1258_leftRows.map Grid.ofRows
private theorem box17503_9_gram1258_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1258_run16 0 0 8 10 (-66487619448584) false = box17503_9_gram1258_left := by decide +kernel

private def box17503_9_gram1258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1258_run16 0 0 8 10 (-66487619448584) true).map Grid.toRows)
private def box17503_9_gram1258_right : Option (Grid 11) := box17503_9_gram1258_rightRows.map Grid.ofRows
private theorem box17503_9_gram1258_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1258_run16 0 0 8 10 (-66487619448584) true = box17503_9_gram1258_right := by decide +kernel

private def box17503_9_gram1259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1258_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a893a853a851a850a8a285a943a381a081))).map Grid.toRows)
private def box17503_9_gram1259_run0 : Option (Grid 11) := box17503_9_gram1259_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1259_run0_eq : (box17503_9_gram1258_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a893a853a851a850a8a285a943a381a081)) = box17503_9_gram1259_run0 := by decide +kernel

private def box17503_9_gram1259_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1259_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a8))).map Grid.toRows)
private def box17503_9_gram1259_run8 : Option (Grid 11) := box17503_9_gram1259_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1259_run8_eq : (box17503_9_gram1259_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a8)) = box17503_9_gram1259_run8 := by decide +kernel

private def box17503_9_gram1259_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1259_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295))).map Grid.toRows)
private def box17503_9_gram1259_run16 : Option (Grid 11) := box17503_9_gram1259_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1259_run16_eq : (box17503_9_gram1259_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295)) = box17503_9_gram1259_run16 := by decide +kernel

private def box17503_9_gram1259_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1259_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a2514031))).map Grid.toRows)
private def box17503_9_gram1259_run24 : Option (Grid 11) := box17503_9_gram1259_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1259_run24_eq : (box17503_9_gram1259_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285a943905292a142a14351a2514031)) = box17503_9_gram1259_run24 := by decide +kernel

private def box17503_9_gram1259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1259_run24.bind (run row17503Orientation.signs 7 0x84208410421082a921a9409882a5))).map Grid.toRows)
private def box17503_9_gram1259_run32 : Option (Grid 11) := box17503_9_gram1259_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1259_run32_eq : (box17503_9_gram1259_run24.bind (run row17503Orientation.signs 7 0x84208410421082a921a9409882a5)) = box17503_9_gram1259_run32 := by decide +kernel

private theorem box17503_9_gram1259_run : box17503_9_gram1258_left.bind (run row17503Orientation.signs 39 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a893a853a851a850a8a285a943a381a081) = box17503_9_gram1259_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a893a853a851a850a8a285a943a381a081 box17503_9_gram1259_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a8 box17503_9_gram1259_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295 box17503_9_gram1259_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x84208410421082a921a9409882a5a285a943905292a142a14351a2514031 box17503_9_gram1259_run24_eq (box17503_9_gram1259_run32_eq))))

def box17503_9_gram1259 : Tree 11 := .close 39 0x84208410421082a921a9409882a5a285a943905292a142a14351a251403150212130321095a893a832a882a58295a94354a192a14351a2514251215095a893a853a851a850a8a285a943a381a081
private theorem box17503_9_gram1259_checked : box17503_9_gram1259.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1258_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1259_run (by decide +kernel)

private def box17503_9_gram1260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1258_right.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a850a882a5a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1260_run0 : Option (Grid 11) := box17503_9_gram1260_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1260_run0_eq : (box17503_9_gram1258_right.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a850a882a5a285a94384a140a1a381a081)) = box17503_9_gram1260_run0 := by decide +kernel

private def box17503_9_gram1260_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1260_run0.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a8))).map Grid.toRows)
private def box17503_9_gram1260_run8 : Option (Grid 11) := box17503_9_gram1260_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1260_run8_eq : (box17503_9_gram1260_run0.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a8)) = box17503_9_gram1260_run8 := by decide +kernel

private def box17503_9_gram1260_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1260_run8.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351))).map Grid.toRows)
private def box17503_9_gram1260_run16 : Option (Grid 11) := box17503_9_gram1260_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1260_run16_eq : (box17503_9_gram1260_run8.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351)) = box17503_9_gram1260_run16 := by decide +kernel

private def box17503_9_gram1260_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1260_run16.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a251))).map Grid.toRows)
private def box17503_9_gram1260_run24 : Option (Grid 11) := box17503_9_gram1260_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1260_run24_eq : (box17503_9_gram1260_run16.bind (run row17503Orientation.signs 8 0x84208410421082a94098905292a142a1a251)) = box17503_9_gram1260_run24 := by decide +kernel

private def box17503_9_gram1260_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1260_run24.bind (run row17503Orientation.signs 1 0x8420))).map Grid.toRows)
private def box17503_9_gram1260_run32 : Option (Grid 11) := box17503_9_gram1260_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1260_run32_eq : (box17503_9_gram1260_run24.bind (run row17503Orientation.signs 1 0x8420)) = box17503_9_gram1260_run32 := by decide +kernel

private theorem box17503_9_gram1260_run : box17503_9_gram1258_right.bind (run row17503Orientation.signs 33 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a850a882a5a285a94384a140a1a381a081) = box17503_9_gram1260_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a850a882a5a285a94384a140a1a381a081 box17503_9_gram1260_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a8 box17503_9_gram1260_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351 box17503_9_gram1260_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x84208410421082a94098905292a142a1a251 box17503_9_gram1260_run24_eq (box17503_9_gram1260_run32_eq))))

def box17503_9_gram1260 : Tree 11 := .close 33 0x84208410421082a94098905292a142a1a25142515021213032a882a58295a9434351a25121a095a893a853a892a891a851a850a882a5a285a94384a140a1a381a081
private theorem box17503_9_gram1260_checked : box17503_9_gram1260.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1258_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1260_run (by decide +kernel)

def box17503_9_gram1258 : Tree 11 := .split 17 0x829595a893a854a192a14381a251a941215091a851a850a891a451a484a1a381a081 8 10 (-66487619448584) box17503_9_gram1259 box17503_9_gram1260
private theorem box17503_9_gram1258_checked : box17503_9_gram1258.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1254_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1258_run box17503_9_gram1258_left_eq box17503_9_gram1258_right_eq box17503_9_gram1259_checked box17503_9_gram1260_checked

def box17503_9_gram1254 : Tree 11 := .split 9 0x954354a193814381503153a851a8a3818031 1 10 (129358459992259) box17503_9_gram1255 box17503_9_gram1258
private theorem box17503_9_gram1254_checked : box17503_9_gram1254.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1250_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1254_run box17503_9_gram1254_left_eq box17503_9_gram1254_right_eq box17503_9_gram1255_checked box17503_9_gram1258_checked

def box17503_9_gram1250 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (186321595754437) box17503_9_gram1251 box17503_9_gram1254
private theorem box17503_9_gram1250_checked : box17503_9_gram1250.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1249_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1250_run box17503_9_gram1250_left_eq box17503_9_gram1250_right_eq box17503_9_gram1251_checked box17503_9_gram1254_checked

private def box17503_9_gram1261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1249_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_9_gram1261_run0 : Option (Grid 11) := box17503_9_gram1261_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1261_run0_eq : (box17503_9_gram1249_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_9_gram1261_run0 := by decide +kernel

private theorem box17503_9_gram1261_run : box17503_9_gram1249_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_9_gram1261_run0 :=
  box17503_9_gram1261_run0_eq

private def box17503_9_gram1261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1261_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1261_left : Option (Grid 11) := box17503_9_gram1261_leftRows.map Grid.ofRows
private theorem box17503_9_gram1261_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1261_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1261_left := by decide +kernel

private def box17503_9_gram1261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1261_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1261_right : Option (Grid 11) := box17503_9_gram1261_rightRows.map Grid.ofRows
private theorem box17503_9_gram1261_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1261_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1261_right := by decide +kernel

private def box17503_9_gram1262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1261_left.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a851a850a884a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1262_run0 : Option (Grid 11) := box17503_9_gram1262_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1262_run0_eq : (box17503_9_gram1261_left.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a851a850a884a140a1a3819381a0818031)) = box17503_9_gram1262_run0 := by decide +kernel

private def box17503_9_gram1262_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1262_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a8))).map Grid.toRows)
private def box17503_9_gram1262_run8 : Option (Grid 11) := box17503_9_gram1262_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1262_run8_eq : (box17503_9_gram1262_run0.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a8)) = box17503_9_gram1262_run8 := by decide +kernel

private def box17503_9_gram1262_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1262_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285))).map Grid.toRows)
private def box17503_9_gram1262_run16 : Option (Grid 11) := box17503_9_gram1262_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1262_run16_eq : (box17503_9_gram1262_run8.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285)) = box17503_9_gram1262_run16 := by decide +kernel

private def box17503_9_gram1262_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1262_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285))).map Grid.toRows)
private def box17503_9_gram1262_run24 : Option (Grid 11) := box17503_9_gram1262_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1262_run24_eq : (box17503_9_gram1262_run16.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285)) = box17503_9_gram1262_run24 := by decide +kernel

private def box17503_9_gram1262_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1262_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a1))).map Grid.toRows)
private def box17503_9_gram1262_run32 : Option (Grid 11) := box17503_9_gram1262_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1262_run32_eq : (box17503_9_gram1262_run24.bind (run row17503Orientation.signs 8 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a1)) = box17503_9_gram1262_run32 := by decide +kernel

private def box17503_9_gram1262_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1262_run32.bind (run row17503Orientation.signs 7 0x905292a190a1a251a94121a09180))).map Grid.toRows)
private def box17503_9_gram1262_run40 : Option (Grid 11) := box17503_9_gram1262_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1262_run40_eq : (box17503_9_gram1262_run32.bind (run row17503Orientation.signs 7 0x905292a190a1a251a94121a09180)) = box17503_9_gram1262_run40 := by decide +kernel

private theorem box17503_9_gram1262_run : box17503_9_gram1261_left.bind (run row17503Orientation.signs 47 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a851a850a884a140a1a3819381a0818031) = box17503_9_gram1262_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a851a850a884a140a1a3819381a0818031 box17503_9_gram1262_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a8 box17503_9_gram1262_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285 box17503_9_gram1262_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285 box17503_9_gram1262_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a1 box17503_9_gram1262_run32_eq (box17503_9_gram1262_run40_eq)))))

def box17503_9_gram1262 : Tree 11 := .close 47 0x905292a190a1a251a94121a091809130a92093a850a891a49084a94340a14381a0418490a980409890439052a285928582a095a8a285a94382a093a8a285a94382a0954354a14381a25193a853a851a850a884a140a1a3819381a0818031
private theorem box17503_9_gram1262_checked : box17503_9_gram1262.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1261_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1262_run (by decide +kernel)

private def box17503_9_gram1263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1261_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a140a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1263_run0 : Option (Grid 11) := box17503_9_gram1263_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1263_run0_eq : (box17503_9_gram1261_right.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a140a1a381a0818031)) = box17503_9_gram1263_run0 := by decide +kernel

private def box17503_9_gram1263_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1263_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a8))).map Grid.toRows)
private def box17503_9_gram1263_run8 : Option (Grid 11) := box17503_9_gram1263_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1263_run8_eq : (box17503_9_gram1263_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a943954354a193814381a251215053a891a8)) = box17503_9_gram1263_run8 := by decide +kernel

private def box17503_9_gram1263_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1263_run8.bind (run row17503Orientation.signs 4 0x93a8a94393a8a943))).map Grid.toRows)
private def box17503_9_gram1263_run16 : Option (Grid 11) := box17503_9_gram1263_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1263_run16_eq : (box17503_9_gram1263_run8.bind (run row17503Orientation.signs 4 0x93a8a94393a8a943)) = box17503_9_gram1263_run16 := by decide +kernel

private theorem box17503_9_gram1263_run : box17503_9_gram1261_right.bind (run row17503Orientation.signs 20 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a140a1a381a0818031) = box17503_9_gram1263_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a140a1a381a0818031 box17503_9_gram1263_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a8a94393a8a943954354a193814381a251215053a891a8 box17503_9_gram1263_run8_eq (box17503_9_gram1263_run16_eq))

private def box17503_9_gram1263_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1263_run16 0 0 8 10 (-53913451339848) false).map Grid.toRows)
private def box17503_9_gram1263_left : Option (Grid 11) := box17503_9_gram1263_leftRows.map Grid.ofRows
private theorem box17503_9_gram1263_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1263_run16 0 0 8 10 (-53913451339848) false = box17503_9_gram1263_left := by decide +kernel

private def box17503_9_gram1263_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1263_run16 0 0 8 10 (-53913451339848) true).map Grid.toRows)
private def box17503_9_gram1263_right : Option (Grid 11) := box17503_9_gram1263_rightRows.map Grid.ofRows
private theorem box17503_9_gram1263_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1263_run16 0 0 8 10 (-53913451339848) true = box17503_9_gram1263_right := by decide +kernel

private def box17503_9_gram1264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1263_left.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a853a851a850a882a5a94384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1264_run0 : Option (Grid 11) := box17503_9_gram1264_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run0_eq : (box17503_9_gram1263_left.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a853a851a850a882a5a94384a1a381a081)) = box17503_9_gram1264_run0 := by decide +kernel

private def box17503_9_gram1264_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run0.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a8))).map Grid.toRows)
private def box17503_9_gram1264_run8 : Option (Grid 11) := box17503_9_gram1264_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run8_eq : (box17503_9_gram1264_run0.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a8)) = box17503_9_gram1264_run8 := by decide +kernel

private def box17503_9_gram1264_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run8.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a58295))).map Grid.toRows)
private def box17503_9_gram1264_run16 : Option (Grid 11) := box17503_9_gram1264_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run16_eq : (box17503_9_gram1264_run8.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a58295)) = box17503_9_gram1264_run16 := by decide +kernel

private def box17503_9_gram1264_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run16.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295))).map Grid.toRows)
private def box17503_9_gram1264_run24 : Option (Grid 11) := box17503_9_gram1264_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run24_eq : (box17503_9_gram1264_run16.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295)) = box17503_9_gram1264_run24 := by decide +kernel

private def box17503_9_gram1264_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run24.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a8))).map Grid.toRows)
private def box17503_9_gram1264_run32 : Option (Grid 11) := box17503_9_gram1264_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run32_eq : (box17503_9_gram1264_run24.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a8)) = box17503_9_gram1264_run32 := by decide +kernel

private def box17503_9_gram1264_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run32.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285))).map Grid.toRows)
private def box17503_9_gram1264_run40 : Option (Grid 11) := box17503_9_gram1264_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run40_eq : (box17503_9_gram1264_run32.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285)) = box17503_9_gram1264_run40 := by decide +kernel

private def box17503_9_gram1264_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run40.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a041))).map Grid.toRows)
private def box17503_9_gram1264_run48 : Option (Grid 11) := box17503_9_gram1264_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run48_eq : (box17503_9_gram1264_run40.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a041)) = box17503_9_gram1264_run48 := by decide +kernel

private def box17503_9_gram1264_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run48.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a041))).map Grid.toRows)
private def box17503_9_gram1264_run56 : Option (Grid 11) := box17503_9_gram1264_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run56_eq : (box17503_9_gram1264_run48.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a041)) = box17503_9_gram1264_run56 := by decide +kernel

private def box17503_9_gram1264_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run56.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a2859285))).map Grid.toRows)
private def box17503_9_gram1264_run64 : Option (Grid 11) := box17503_9_gram1264_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run64_eq : (box17503_9_gram1264_run56.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a2859285)) = box17503_9_gram1264_run64 := by decide +kernel

private def box17503_9_gram1264_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run64.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a0849040989285))).map Grid.toRows)
private def box17503_9_gram1264_run72 : Option (Grid 11) := box17503_9_gram1264_run72Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run72_eq : (box17503_9_gram1264_run64.bind (run row17503Orientation.signs 8 0x95a893a850a84098a94390524381a251a041502121a0849040989285)) = box17503_9_gram1264_run72 := by decide +kernel

private def box17503_9_gram1264_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_run72.bind (run row17503Orientation.signs 6 0x95a893a850a84098a9439052))).map Grid.toRows)
private def box17503_9_gram1264_run80 : Option (Grid 11) := box17503_9_gram1264_run80Rows.map Grid.ofRows
private theorem box17503_9_gram1264_run80_eq : (box17503_9_gram1264_run72.bind (run row17503Orientation.signs 6 0x95a893a850a84098a9439052)) = box17503_9_gram1264_run80 := by decide +kernel

private theorem box17503_9_gram1264_run : box17503_9_gram1263_left.bind (run row17503Orientation.signs 86 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a853a851a850a882a5a94384a1a381a081) = box17503_9_gram1264_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a853a851a850a882a5a94384a1a381a081 box17503_9_gram1264_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a8 box17503_9_gram1264_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a58295 box17503_9_gram1264_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295 box17503_9_gram1264_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a8 box17503_9_gram1264_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285 box17503_9_gram1264_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a041 box17503_9_gram1264_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a041 box17503_9_gram1264_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a2859285 box17503_9_gram1264_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x95a893a850a84098a94390524381a251a041502121a0849040989285 box17503_9_gram1264_run72_eq (box17503_9_gram1264_run80_eq))))))))))

private def box17503_9_gram1264_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1264_run80 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1264_left : Option (Grid 11) := box17503_9_gram1264_leftRows.map Grid.ofRows
private theorem box17503_9_gram1264_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1264_run80 0 0 1 10 (129358459992259) false = box17503_9_gram1264_left := by decide +kernel

private def box17503_9_gram1264_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1264_run80 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1264_right : Option (Grid 11) := box17503_9_gram1264_rightRows.map Grid.ofRows
private theorem box17503_9_gram1264_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1264_run80 0 0 1 10 (129358459992259) true = box17503_9_gram1264_right := by decide +kernel

private def box17503_9_gram1265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381a081a251a041502121a084909130a310))).map Grid.toRows)
private def box17503_9_gram1265_run0 : Option (Grid 11) := box17503_9_gram1265_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1265_run0_eq : (box17503_9_gram1264_left.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381a081a251a041502121a084909130a310)) = box17503_9_gram1265_run0 := by decide +kernel

private def box17503_9_gram1265_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1265_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381))).map Grid.toRows)
private def box17503_9_gram1265_run8 : Option (Grid 11) := box17503_9_gram1265_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1265_run8_eq : (box17503_9_gram1265_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381)) = box17503_9_gram1265_run8 := by decide +kernel

private def box17503_9_gram1265_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1265_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184))).map Grid.toRows)
private def box17503_9_gram1265_run16 : Option (Grid 11) := box17503_9_gram1265_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1265_run16_eq : (box17503_9_gram1265_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184)) = box17503_9_gram1265_run16 := by decide +kernel

private def box17503_9_gram1265_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1265_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a280324091404210))).map Grid.toRows)
private def box17503_9_gram1265_run24 : Option (Grid 11) := box17503_9_gram1265_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1265_run24_eq : (box17503_9_gram1265_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251a94121a03290a980a280324091404210)) = box17503_9_gram1265_run24 := by decide +kernel

private def box17503_9_gram1265_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1265_run24.bind (run row17503Orientation.signs 4 0x439292a142a1a251))).map Grid.toRows)
private def box17503_9_gram1265_run32 : Option (Grid 11) := box17503_9_gram1265_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1265_run32_eq : (box17503_9_gram1265_run24.bind (run row17503Orientation.signs 4 0x439292a142a1a251)) = box17503_9_gram1265_run32 := by decide +kernel

private theorem box17503_9_gram1265_run : box17503_9_gram1264_left.bind (run row17503Orientation.signs 36 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381a081a251a041502121a084909130a310) = box17503_9_gram1265_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381a081a251a041502121a084909130a310 box17503_9_gram1265_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381 box17503_9_gram1265_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184 box17503_9_gram1265_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x439292a142a1a251a94121a03290a980a280324091404210 box17503_9_gram1265_run24_eq (box17503_9_gram1265_run32_eq))))

def box17503_9_gram1265 : Tree 11 := .close 36 0x439292a142a1a251a94121a03290a980a28032409140421093a892a832a851a8409882a582959184a9439043905284a192a140a1a3814381a081a251a041502121a084909130a310
private theorem box17503_9_gram1265_checked : box17503_9_gram1265.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1264_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1265_run (by decide +kernel)

private def box17503_9_gram1266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1264_right.bind (run row17503Orientation.signs 8 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a943905284a140a1a3814381a041502121a08490))).map Grid.toRows)
private def box17503_9_gram1266_run0 : Option (Grid 11) := box17503_9_gram1266_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1266_run0_eq : (box17503_9_gram1264_right.bind (run row17503Orientation.signs 8 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a943905284a140a1a3814381a041502121a08490)) = box17503_9_gram1266_run0 := by decide +kernel

private def box17503_9_gram1266_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1266_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a9439052))).map Grid.toRows)
private def box17503_9_gram1266_run8 : Option (Grid 11) := box17503_9_gram1266_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1266_run8_eq : (box17503_9_gram1266_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a9439052)) = box17503_9_gram1266_run8 := by decide +kernel

private def box17503_9_gram1266_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1266_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1502121a0a28091809130431095a8))).map Grid.toRows)
private def box17503_9_gram1266_run16 : Option (Grid 11) := box17503_9_gram1266_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1266_run16_eq : (box17503_9_gram1266_run8.bind (run row17503Orientation.signs 8 0x80944093905292a1502121a0a28091809130431095a8)) = box17503_9_gram1266_run16 := by decide +kernel

private def box17503_9_gram1266_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1266_run16.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_9_gram1266_run24 : Option (Grid 11) := box17503_9_gram1266_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1266_run24_eq : (box17503_9_gram1266_run16.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_9_gram1266_run24 := by decide +kernel

private theorem box17503_9_gram1266_run : box17503_9_gram1264_right.bind (run row17503Orientation.signs 27 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a943905284a140a1a3814381a041502121a08490) = box17503_9_gram1266_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a943905284a140a1a3814381a041502121a08490 box17503_9_gram1266_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a9439052 box17503_9_gram1266_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905292a1502121a0a28091809130431095a8 box17503_9_gram1266_run16_eq (box17503_9_gram1266_run24_eq)))

def box17503_9_gram1266 : Tree 11 := .close 27 0x80944093905292a1502121a0a28091809130431095a893a851a850a84098829591a4a943905284a140a1a3814381a041502121a08490
private theorem box17503_9_gram1266_checked : box17503_9_gram1266.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1264_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1266_run (by decide +kernel)

def box17503_9_gram1264 : Tree 11 := .split 86 0x95a893a850a84098a94390524381a251a041502121a08490409892859052a251a04182a021a04098a28592859052a04182a04098a28592859052a04182a050984098a285928590439052a04182a04098a2859285905282a0a2859285a25182a021a08295a285a25121a095a88295a285a943a25121a095a893a88295a2859285a943a25121a093a882a582959285a9434381a2515031215095a893a853a851a850a882a5a94384a1a381a081 1 10 (129358459992259) box17503_9_gram1265 box17503_9_gram1266
private theorem box17503_9_gram1264_checked : box17503_9_gram1264.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1263_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1264_run box17503_9_gram1264_left_eq box17503_9_gram1264_right_eq box17503_9_gram1265_checked box17503_9_gram1266_checked

private def box17503_9_gram1267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1263_right.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1267_run0 : Option (Grid 11) := box17503_9_gram1267_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run0_eq : (box17503_9_gram1263_right.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a853a851a850a8a94384a140a1a381a081)) = box17503_9_gram1267_run0 := by decide +kernel

private def box17503_9_gram1267_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a8))).map Grid.toRows)
private def box17503_9_gram1267_run8 : Option (Grid 11) := box17503_9_gram1267_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run8_eq : (box17503_9_gram1267_run0.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a8)) = box17503_9_gram1267_run8 := by decide +kernel

private def box17503_9_gram1267_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a88295))).map Grid.toRows)
private def box17503_9_gram1267_run16 : Option (Grid 11) := box17503_9_gram1267_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run16_eq : (box17503_9_gram1267_run8.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a88295)) = box17503_9_gram1267_run16 := by decide +kernel

private def box17503_9_gram1267_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a8))).map Grid.toRows)
private def box17503_9_gram1267_run24 : Option (Grid 11) := box17503_9_gram1267_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run24_eq : (box17503_9_gram1267_run16.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a8)) = box17503_9_gram1267_run24 := by decide +kernel

private def box17503_9_gram1267_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0))).map Grid.toRows)
private def box17503_9_gram1267_run32 : Option (Grid 11) := box17503_9_gram1267_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run32_eq : (box17503_9_gram1267_run24.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0)) = box17503_9_gram1267_run32 := by decide +kernel

private def box17503_9_gram1267_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run32.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490))).map Grid.toRows)
private def box17503_9_gram1267_run40 : Option (Grid 11) := box17503_9_gram1267_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run40_eq : (box17503_9_gram1267_run32.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490)) = box17503_9_gram1267_run40 := by decide +kernel

private def box17503_9_gram1267_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run40.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943))).map Grid.toRows)
private def box17503_9_gram1267_run48 : Option (Grid 11) := box17503_9_gram1267_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run48_eq : (box17503_9_gram1267_run40.bind (run row17503Orientation.signs 8 0x9320321032a921a993a892a891a890a8a298a943)) = box17503_9_gram1267_run48 := by decide +kernel

private def box17503_9_gram1267_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1267_run48.bind (run row17503Orientation.signs 2 0x93203210))).map Grid.toRows)
private def box17503_9_gram1267_run56 : Option (Grid 11) := box17503_9_gram1267_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1267_run56_eq : (box17503_9_gram1267_run48.bind (run row17503Orientation.signs 2 0x93203210)) = box17503_9_gram1267_run56 := by decide +kernel

private theorem box17503_9_gram1267_run : box17503_9_gram1263_right.bind (run row17503Orientation.signs 58 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a853a851a850a8a94384a140a1a381a081) = box17503_9_gram1267_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a853a851a850a8a94384a140a1a381a081 box17503_9_gram1267_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a8 box17503_9_gram1267_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a88295 box17503_9_gram1267_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a8 box17503_9_gram1267_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0 box17503_9_gram1267_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490 box17503_9_gram1267_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x9320321032a921a993a892a891a890a8a298a943 box17503_9_gram1267_run48_eq (box17503_9_gram1267_run56_eq)))))))

def box17503_9_gram1267 : Tree 11 := .close 58 0x9320321032a921a993a892a891a890a8a298a943905292a14381a251502182a021a08490a38093a8a285a94390524381a04182a0849040988295a2859285905282a095a88295a2859285a94382a095a893a882959285a943a251503182a0215095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_9_gram1267_checked : box17503_9_gram1267.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1263_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1267_run (by decide +kernel)

def box17503_9_gram1263 : Tree 11 := .split 20 0x93a8a94393a8a943954354a193814381a251215053a891a851a850a884a150a140a1a381a0818031 8 10 (-53913451339848) box17503_9_gram1264 box17503_9_gram1267
private theorem box17503_9_gram1263_checked : box17503_9_gram1263.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1261_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1263_run box17503_9_gram1263_left_eq box17503_9_gram1263_right_eq box17503_9_gram1264_checked box17503_9_gram1267_checked

def box17503_9_gram1261 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (186321595754437) box17503_9_gram1262 box17503_9_gram1263
private theorem box17503_9_gram1261_checked : box17503_9_gram1261.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1249_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1261_run box17503_9_gram1261_left_eq box17503_9_gram1261_right_eq box17503_9_gram1262_checked box17503_9_gram1263_checked

def box17503_9_gram1249 : Tree 11 := .split 0 0x0 8 10 (-60200535394216) box17503_9_gram1250 box17503_9_gram1261
theorem box17503_9_gram1249_checked : box17503_9_gram1249.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1248_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1249_run box17503_9_gram1249_left_eq box17503_9_gram1249_right_eq box17503_9_gram1250_checked box17503_9_gram1261_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
