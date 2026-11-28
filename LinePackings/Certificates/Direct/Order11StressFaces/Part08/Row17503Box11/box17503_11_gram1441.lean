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
private theorem box17503_11_gram1441_run : box17503_11_gram1440_left.bind (run row17503Orientation.signs 0 0x0) = box17503_11_gram1440_left :=
  run_from_zero row17503Orientation.signs 0 box17503_11_gram1440_left

private def box17503_11_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1440_left 0 0 8 10 (-62136645636466) false).map Grid.toRows)
private def box17503_11_gram1441_left : Option (Grid 11) := box17503_11_gram1441_leftRows.map Grid.ofRows
private theorem box17503_11_gram1441_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1440_left 0 0 8 10 (-62136645636466) false = box17503_11_gram1441_left := by decide +kernel

private def box17503_11_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1440_left 0 0 8 10 (-62136645636466) true).map Grid.toRows)
private def box17503_11_gram1441_right : Option (Grid 11) := box17503_11_gram1441_rightRows.map Grid.ofRows
private theorem box17503_11_gram1441_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1440_left 0 0 8 10 (-62136645636466) true = box17503_11_gram1441_right := by decide +kernel

private def box17503_11_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1441_left.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_11_gram1442_run0 : Option (Grid 11) := box17503_11_gram1442_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1442_run0_eq : (box17503_11_gram1441_left.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_11_gram1442_run0 := by decide +kernel

private theorem box17503_11_gram1442_run : box17503_11_gram1441_left.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_11_gram1442_run0 :=
  box17503_11_gram1442_run0_eq

private def box17503_11_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1442_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1442_left : Option (Grid 11) := box17503_11_gram1442_leftRows.map Grid.ofRows
private theorem box17503_11_gram1442_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1442_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1442_left := by decide +kernel

private def box17503_11_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1442_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1442_right : Option (Grid 11) := box17503_11_gram1442_rightRows.map Grid.ofRows
private theorem box17503_11_gram1442_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1442_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1442_right := by decide +kernel

private def box17503_11_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1442_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381938143818031))).map Grid.toRows)
private def box17503_11_gram1443_run0 : Option (Grid 11) := box17503_11_gram1443_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1443_run0_eq : (box17503_11_gram1442_left.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381938143818031)) = box17503_11_gram1443_run0 := by decide +kernel

private def box17503_11_gram1443_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1443_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_11_gram1443_run8 : Option (Grid 11) := box17503_11_gram1443_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1443_run8_eq : (box17503_11_gram1443_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_11_gram1443_run8 := by decide +kernel

private theorem box17503_11_gram1443_run : box17503_11_gram1442_left.bind (run row17503Orientation.signs 9 0x954354a1903153a851a8a381938143818031) = box17503_11_gram1443_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1903153a851a8a381938143818031 box17503_11_gram1443_run0_eq (box17503_11_gram1443_run8_eq)

private def box17503_11_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1443_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1443_left : Option (Grid 11) := box17503_11_gram1443_leftRows.map Grid.ofRows
private theorem box17503_11_gram1443_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1443_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1443_left := by decide +kernel

private def box17503_11_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1443_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1443_right : Option (Grid 11) := box17503_11_gram1443_rightRows.map Grid.ofRows
private theorem box17503_11_gram1443_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1443_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1443_right := by decide +kernel

private def box17503_11_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1443_left.bind (run row17503Orientation.signs 8 0x829595a8a2859285a94382a095a893a8a285a94382a093a8a94375a14381a25151a884a1a381a081))).map Grid.toRows)
private def box17503_11_gram1444_run0 : Option (Grid 11) := box17503_11_gram1444_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1444_run0_eq : (box17503_11_gram1443_left.bind (run row17503Orientation.signs 8 0x829595a8a2859285a94382a095a893a8a285a94382a093a8a94375a14381a25151a884a1a381a081)) = box17503_11_gram1444_run0 := by decide +kernel

private def box17503_11_gram1444_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1444_run0.bind (run row17503Orientation.signs 8 0x829595a8a2859285a94382a095a893a8a285a94382a093a8))).map Grid.toRows)
private def box17503_11_gram1444_run8 : Option (Grid 11) := box17503_11_gram1444_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1444_run8_eq : (box17503_11_gram1444_run0.bind (run row17503Orientation.signs 8 0x829595a8a2859285a94382a095a893a8a285a94382a093a8)) = box17503_11_gram1444_run8 := by decide +kernel

private def box17503_11_gram1444_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1444_run8.bind (run row17503Orientation.signs 4 0x829595a8a2859285))).map Grid.toRows)
private def box17503_11_gram1444_run16 : Option (Grid 11) := box17503_11_gram1444_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1444_run16_eq : (box17503_11_gram1444_run8.bind (run row17503Orientation.signs 4 0x829595a8a2859285)) = box17503_11_gram1444_run16 := by decide +kernel

private theorem box17503_11_gram1444_run : box17503_11_gram1443_left.bind (run row17503Orientation.signs 20 0x829595a8a2859285a94382a095a893a8a285a94382a093a8a94375a14381a25151a884a1a381a081) = box17503_11_gram1444_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x829595a8a2859285a94382a095a893a8a285a94382a093a8a94375a14381a25151a884a1a381a081 box17503_11_gram1444_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x829595a8a2859285a94382a095a893a8a285a94382a093a8 box17503_11_gram1444_run8_eq (box17503_11_gram1444_run16_eq))

private def box17503_11_gram1444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1444_run16 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1444_left : Option (Grid 11) := box17503_11_gram1444_leftRows.map Grid.ofRows
private theorem box17503_11_gram1444_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1444_run16 0 0 8 10 (-68374803322186) false = box17503_11_gram1444_left := by decide +kernel

private def box17503_11_gram1444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1444_run16 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1444_right : Option (Grid 11) := box17503_11_gram1444_rightRows.map Grid.ofRows
private theorem box17503_11_gram1444_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1444_run16 0 0 8 10 (-68374803322186) true = box17503_11_gram1444_right := by decide +kernel

private def box17503_11_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1444_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a851a8a285918487a3a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1445_run0 : Option (Grid 11) := box17503_11_gram1445_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1445_run0_eq : (box17503_11_gram1444_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a851a8a285918487a3a94384a1a381a081)) = box17503_11_gram1445_run0 := by decide +kernel

private def box17503_11_gram1445_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1445_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a8))).map Grid.toRows)
private def box17503_11_gram1445_run8 : Option (Grid 11) := box17503_11_gram1445_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1445_run8_eq : (box17503_11_gram1445_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a8)) = box17503_11_gram1445_run8 := by decide +kernel

private def box17503_11_gram1445_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1445_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a29892768295))).map Grid.toRows)
private def box17503_11_gram1445_run16 : Option (Grid 11) := box17503_11_gram1445_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1445_run16_eq : (box17503_11_gram1445_run8.bind (run row17503Orientation.signs 7 0x312032a921a993a8a29892768295)) = box17503_11_gram1445_run16 := by decide +kernel

private theorem box17503_11_gram1445_run : box17503_11_gram1444_left.bind (run row17503Orientation.signs 23 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a851a8a285918487a3a94384a1a381a081) = box17503_11_gram1445_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a851a8a285918487a3a94384a1a381a081 box17503_11_gram1445_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a8 box17503_11_gram1445_run8_eq (box17503_11_gram1445_run16_eq))

def box17503_11_gram1445 : Tree 11 := .close 23 0x312032a921a993a8a29892768295a9434381a251725121a097a895a893a851a8a285918487a3a94384a1a381a081
private theorem box17503_11_gram1445_checked : box17503_11_gram1445.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1444_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1445_run (by decide +kernel)

private def box17503_11_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1444_right.bind (run row17503Orientation.signs 8 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285918487a3a94384a1a381a08182a021a0))).map Grid.toRows)
private def box17503_11_gram1446_run0 : Option (Grid 11) := box17503_11_gram1446_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1446_run0_eq : (box17503_11_gram1444_right.bind (run row17503Orientation.signs 8 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285918487a3a94384a1a381a08182a021a0)) = box17503_11_gram1446_run0 := by decide +kernel

private def box17503_11_gram1446_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1446_run0.bind (run row17503Orientation.signs 8 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285))).map Grid.toRows)
private def box17503_11_gram1446_run8 : Option (Grid 11) := box17503_11_gram1446_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1446_run8_eq : (box17503_11_gram1446_run0.bind (run row17503Orientation.signs 8 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285)) = box17503_11_gram1446_run8 := by decide +kernel

private def box17503_11_gram1446_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1446_run8.bind (run row17503Orientation.signs 8 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0))).map Grid.toRows)
private def box17503_11_gram1446_run16 : Option (Grid 11) := box17503_11_gram1446_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1446_run16_eq : (box17503_11_gram1446_run8.bind (run row17503Orientation.signs 8 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0)) = box17503_11_gram1446_run16 := by decide +kernel

private def box17503_11_gram1446_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1446_run16.bind (run row17503Orientation.signs 7 0x32a772969276a285928532544293))).map Grid.toRows)
private def box17503_11_gram1446_run24 : Option (Grid 11) := box17503_11_gram1446_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1446_run24_eq : (box17503_11_gram1446_run16.bind (run row17503Orientation.signs 7 0x32a772969276a285928532544293)) = box17503_11_gram1446_run24 := by decide +kernel

private theorem box17503_11_gram1446_run : box17503_11_gram1444_right.bind (run row17503Orientation.signs 31 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285918487a3a94384a1a381a08182a021a0) = box17503_11_gram1446_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285918487a3a94384a1a381a08182a021a0 box17503_11_gram1446_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285 box17503_11_gram1446_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0 box17503_11_gram1446_run16_eq (box17503_11_gram1446_run24_eq)))

def box17503_11_gram1446 : Tree 11 := .close 31 0x32a772969276a285928532544293976254a192a1a2517251425182a021a0321097a893a853a851a84298a2859285918487a3a94384a1a381a08182a021a0
private theorem box17503_11_gram1446_checked : box17503_11_gram1446.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1444_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1446_run (by decide +kernel)

def box17503_11_gram1444 : Tree 11 := .split 20 0x829595a8a2859285a94382a095a893a8a285a94382a093a8a94375a14381a25151a884a1a381a081 8 10 (-68374803322186) box17503_11_gram1445 box17503_11_gram1446
private theorem box17503_11_gram1444_checked : box17503_11_gram1444.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1443_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1444_run box17503_11_gram1444_left_eq box17503_11_gram1444_right_eq box17503_11_gram1445_checked box17503_11_gram1446_checked

private def box17503_11_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1443_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a9434381a25193a851a891a484a1a381a081))).map Grid.toRows)
private def box17503_11_gram1447_run0 : Option (Grid 11) := box17503_11_gram1447_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1447_run0_eq : (box17503_11_gram1443_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a9434381a25193a851a891a484a1a381a081)) = box17503_11_gram1447_run0 := by decide +kernel

private def box17503_11_gram1447_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1447_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a943))).map Grid.toRows)
private def box17503_11_gram1447_run8 : Option (Grid 11) := box17503_11_gram1447_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1447_run8_eq : (box17503_11_gram1447_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a943)) = box17503_11_gram1447_run8 := by decide +kernel

private def box17503_11_gram1447_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1447_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a08295a285a25121a095a893a882959285a943))).map Grid.toRows)
private def box17503_11_gram1447_run16 : Option (Grid 11) := box17503_11_gram1447_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1447_run16_eq : (box17503_11_gram1447_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a08295a285a25121a095a893a882959285a943)) = box17503_11_gram1447_run16 := by decide +kernel

private def box17503_11_gram1447_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1447_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a08295))).map Grid.toRows)
private def box17503_11_gram1447_run24 : Option (Grid 11) := box17503_11_gram1447_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1447_run24_eq : (box17503_11_gram1447_run16.bind (run row17503Orientation.signs 5 0xa25121a0a25121a08295)) = box17503_11_gram1447_run24 := by decide +kernel

private theorem box17503_11_gram1447_run : box17503_11_gram1443_right.bind (run row17503Orientation.signs 29 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a9434381a25193a851a891a484a1a381a081) = box17503_11_gram1447_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a9434381a25193a851a891a484a1a381a081 box17503_11_gram1447_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a943 box17503_11_gram1447_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a08295a285a25121a095a893a882959285a943 box17503_11_gram1447_run16_eq (box17503_11_gram1447_run24_eq)))

private def box17503_11_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1447_run24 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1447_left : Option (Grid 11) := box17503_11_gram1447_leftRows.map Grid.ofRows
private theorem box17503_11_gram1447_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1447_run24 0 0 8 10 (-68374803322186) false = box17503_11_gram1447_left := by decide +kernel

private def box17503_11_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1447_run24 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1447_right : Option (Grid 11) := box17503_11_gram1447_rightRows.map Grid.ofRows
private theorem box17503_11_gram1447_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1447_run24 0 0 8 10 (-68374803322186) true = box17503_11_gram1447_right := by decide +kernel

private def box17503_11_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1447_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a891a851a850a8a285a94340a1a381a081))).map Grid.toRows)
private def box17503_11_gram1448_run0 : Option (Grid 11) := box17503_11_gram1448_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1448_run0_eq : (box17503_11_gram1447_left.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a891a851a850a8a285a94340a1a381a081)) = box17503_11_gram1448_run0 := by decide +kernel

private def box17503_11_gram1448_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1448_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a8))).map Grid.toRows)
private def box17503_11_gram1448_run8 : Option (Grid 11) := box17503_11_gram1448_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1448_run8_eq : (box17503_11_gram1448_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a8)) = box17503_11_gram1448_run8 := by decide +kernel

private def box17503_11_gram1448_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1448_run8.bind (run row17503Orientation.signs 7 0x80944093905292a1a25150212130))).map Grid.toRows)
private def box17503_11_gram1448_run16 : Option (Grid 11) := box17503_11_gram1448_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1448_run16_eq : (box17503_11_gram1448_run8.bind (run row17503Orientation.signs 7 0x80944093905292a1a25150212130)) = box17503_11_gram1448_run16 := by decide +kernel

private theorem box17503_11_gram1448_run : box17503_11_gram1447_left.bind (run row17503Orientation.signs 23 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a891a851a850a8a285a94340a1a381a081) = box17503_11_gram1448_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a891a851a850a8a285a94340a1a381a081 box17503_11_gram1448_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a8 box17503_11_gram1448_run8_eq (box17503_11_gram1448_run16_eq))

def box17503_11_gram1448 : Tree 11 := .close 23 0x80944093905292a1a25150212130321093a832a882a58295a25121a095a891a851a850a8a285a94340a1a381a081
private theorem box17503_11_gram1448_checked : box17503_11_gram1448.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1447_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1448_run (by decide +kernel)

private def box17503_11_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1447_right.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1449_run0 : Option (Grid 11) := box17503_11_gram1449_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1449_run0_eq : (box17503_11_gram1447_right.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081a25121a0)) = box17503_11_gram1449_run0 := by decide +kernel

private def box17503_11_gram1449_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1449_run0.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a285))).map Grid.toRows)
private def box17503_11_gram1449_run8 : Option (Grid 11) := box17503_11_gram1449_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1449_run8_eq : (box17503_11_gram1449_run0.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a285)) = box17503_11_gram1449_run8 := by decide +kernel

private def box17503_11_gram1449_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1449_run8.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a0))).map Grid.toRows)
private def box17503_11_gram1449_run16 : Option (Grid 11) := box17503_11_gram1449_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1449_run16_eq : (box17503_11_gram1449_run8.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a0)) = box17503_11_gram1449_run16 := by decide +kernel

private def box17503_11_gram1449_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1449_run16.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a943))).map Grid.toRows)
private def box17503_11_gram1449_run24 : Option (Grid 11) := box17503_11_gram1449_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1449_run24_eq : (box17503_11_gram1449_run16.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a943)) = box17503_11_gram1449_run24 := by decide +kernel

private def box17503_11_gram1449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1449_run24.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a9))).map Grid.toRows)
private def box17503_11_gram1449_run32 : Option (Grid 11) := box17503_11_gram1449_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1449_run32_eq : (box17503_11_gram1449_run24.bind (run row17503Orientation.signs 8 0xa932a941a3213290a280928091802180824032404230213082a9)) = box17503_11_gram1449_run32 := by decide +kernel

private def box17503_11_gram1449_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1449_run32.bind (run row17503Orientation.signs 5 0xa932a941a3213290a280))).map Grid.toRows)
private def box17503_11_gram1449_run40 : Option (Grid 11) := box17503_11_gram1449_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1449_run40_eq : (box17503_11_gram1449_run32.bind (run row17503Orientation.signs 5 0xa932a941a3213290a280)) = box17503_11_gram1449_run40 := by decide +kernel

private theorem box17503_11_gram1449_run : box17503_11_gram1447_right.bind (run row17503Orientation.signs 45 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081a25121a0) = box17503_11_gram1449_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081a25121a0 box17503_11_gram1449_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a285 box17503_11_gram1449_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a0 box17503_11_gram1449_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a943 box17503_11_gram1449_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa932a941a3213290a280928091802180824032404230213082a9 box17503_11_gram1449_run32_eq (box17503_11_gram1449_run40_eq)))))

def box17503_11_gram1449 : Tree 11 := .close 45 0xa932a941a3213290a280928091802180824032404230213082a993a832a8429840988295a2859285a9439043905292a14381a2514251503182a021a095a893a853a891a851a850a8a2859184a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1449_checked : box17503_11_gram1449.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1447_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1449_run (by decide +kernel)

def box17503_11_gram1447 : Tree 11 := .split 29 0xa25121a0a25121a08295a285a25121a095a893a882959285a943a25182a021a095a893a8a94393a8a9434381a25193a851a891a484a1a381a081 8 10 (-68374803322186) box17503_11_gram1448 box17503_11_gram1449
private theorem box17503_11_gram1447_checked : box17503_11_gram1447.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1443_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1447_run box17503_11_gram1447_left_eq box17503_11_gram1447_right_eq box17503_11_gram1448_checked box17503_11_gram1449_checked

def box17503_11_gram1443 : Tree 11 := .split 9 0x954354a1903153a851a8a381938143818031 1 10 (130756380179380) box17503_11_gram1444 box17503_11_gram1447
private theorem box17503_11_gram1443_checked : box17503_11_gram1443.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1442_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1443_run box17503_11_gram1443_left_eq box17503_11_gram1443_right_eq box17503_11_gram1444_checked box17503_11_gram1447_checked

private def box17503_11_gram1450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1442_right.bind (run row17503Orientation.signs 8 0x954354a193814381503153a891a851a8a3818031))).map Grid.toRows)
private def box17503_11_gram1450_run0 : Option (Grid 11) := box17503_11_gram1450_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1450_run0_eq : (box17503_11_gram1442_right.bind (run row17503Orientation.signs 8 0x954354a193814381503153a891a851a8a3818031)) = box17503_11_gram1450_run0 := by decide +kernel

private def box17503_11_gram1450_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1450_run0.bind (run row17503Orientation.signs 2 0x954354a1))).map Grid.toRows)
private def box17503_11_gram1450_run8 : Option (Grid 11) := box17503_11_gram1450_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1450_run8_eq : (box17503_11_gram1450_run0.bind (run row17503Orientation.signs 2 0x954354a1)) = box17503_11_gram1450_run8 := by decide +kernel

private theorem box17503_11_gram1450_run : box17503_11_gram1442_right.bind (run row17503Orientation.signs 10 0x954354a193814381503153a891a851a8a3818031) = box17503_11_gram1450_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x954354a193814381503153a891a851a8a3818031 box17503_11_gram1450_run0_eq (box17503_11_gram1450_run8_eq)

private def box17503_11_gram1450_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1450_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1450_left : Option (Grid 11) := box17503_11_gram1450_leftRows.map Grid.ofRows
private theorem box17503_11_gram1450_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1450_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1450_left := by decide +kernel

private def box17503_11_gram1450_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1450_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1450_right : Option (Grid 11) := box17503_11_gram1450_rightRows.map Grid.ofRows
private theorem box17503_11_gram1450_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1450_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1450_right := by decide +kernel

private def box17503_11_gram1451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1450_left.bind (run row17503Orientation.signs 5 0x54a14381a25151a884a1))).map Grid.toRows)
private def box17503_11_gram1451_run0 : Option (Grid 11) := box17503_11_gram1451_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1451_run0_eq : (box17503_11_gram1450_left.bind (run row17503Orientation.signs 5 0x54a14381a25151a884a1)) = box17503_11_gram1451_run0 := by decide +kernel

private theorem box17503_11_gram1451_run : box17503_11_gram1450_left.bind (run row17503Orientation.signs 5 0x54a14381a25151a884a1) = box17503_11_gram1451_run0 :=
  box17503_11_gram1451_run0_eq

private def box17503_11_gram1451_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1451_run0 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1451_left : Option (Grid 11) := box17503_11_gram1451_leftRows.map Grid.ofRows
private theorem box17503_11_gram1451_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1451_run0 0 0 8 10 (-68374803322186) false = box17503_11_gram1451_left := by decide +kernel

private def box17503_11_gram1451_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1451_run0 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1451_right : Option (Grid 11) := box17503_11_gram1451_rightRows.map Grid.ofRows
private theorem box17503_11_gram1451_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1451_run0 0 0 8 10 (-68374803322186) true = box17503_11_gram1451_right := by decide +kernel

private def box17503_11_gram1452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1451_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_11_gram1452_run0 : Option (Grid 11) := box17503_11_gram1452_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run0_eq : (box17503_11_gram1451_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081)) = box17503_11_gram1452_run0 := by decide +kernel

private def box17503_11_gram1452_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1452_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a8))).map Grid.toRows)
private def box17503_11_gram1452_run8 : Option (Grid 11) := box17503_11_gram1452_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run8_eq : (box17503_11_gram1452_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a8)) = box17503_11_gram1452_run8 := by decide +kernel

private def box17503_11_gram1452_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1452_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295))).map Grid.toRows)
private def box17503_11_gram1452_run16 : Option (Grid 11) := box17503_11_gram1452_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run16_eq : (box17503_11_gram1452_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295)) = box17503_11_gram1452_run16 := by decide +kernel

private def box17503_11_gram1452_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1452_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285))).map Grid.toRows)
private def box17503_11_gram1452_run24 : Option (Grid 11) := box17503_11_gram1452_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run24_eq : (box17503_11_gram1452_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285)) = box17503_11_gram1452_run24 := by decide +kernel

private def box17503_11_gram1452_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1452_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1))).map Grid.toRows)
private def box17503_11_gram1452_run32 : Option (Grid 11) := box17503_11_gram1452_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run32_eq : (box17503_11_gram1452_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1)) = box17503_11_gram1452_run32 := by decide +kernel

private def box17503_11_gram1452_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1452_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a25121303210))).map Grid.toRows)
private def box17503_11_gram1452_run40 : Option (Grid 11) := box17503_11_gram1452_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run40_eq : (box17503_11_gram1452_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a1a25121303210)) = box17503_11_gram1452_run40 := by decide +kernel

private def box17503_11_gram1452_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1452_run40.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_11_gram1452_run48 : Option (Grid 11) := box17503_11_gram1452_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1452_run48_eq : (box17503_11_gram1452_run40.bind (run row17503Orientation.signs 1 0x3210)) = box17503_11_gram1452_run48 := by decide +kernel

private theorem box17503_11_gram1452_run : box17503_11_gram1451_left.bind (run row17503Orientation.signs 49 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081) = box17503_11_gram1452_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081 box17503_11_gram1452_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a8 box17503_11_gram1452_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295 box17503_11_gram1452_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285 box17503_11_gram1452_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1 box17503_11_gram1452_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x321021a43294429392a142a1a25121303210 box17503_11_gram1452_run40_eq (box17503_11_gram1452_run48_eq))))))

def box17503_11_gram1452 : Tree 11 := .close 49 0x321021a43294429392a142a1a2512130321093a832a8429682a58295a285a94392a1a251213095a893a832a882a58295a285a94392434351321064a995a893a88295a94354a192a14351a2514251215095a893a853a891a851a850a8a943a381a081
private theorem box17503_11_gram1452_checked : box17503_11_gram1452.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1451_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1452_run (by decide +kernel)

private def box17503_11_gram1453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1451_right.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1453_run0 : Option (Grid 11) := box17503_11_gram1453_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1453_run0_eq : (box17503_11_gram1451_right.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94384a1a381a081)) = box17503_11_gram1453_run0 := by decide +kernel

private def box17503_11_gram1453_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1453_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a251))).map Grid.toRows)
private def box17503_11_gram1453_run8 : Option (Grid 11) := box17503_11_gram1453_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1453_run8_eq : (box17503_11_gram1453_run0.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a251)) = box17503_11_gram1453_run8 := by decide +kernel

private def box17503_11_gram1453_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1453_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a943))).map Grid.toRows)
private def box17503_11_gram1453_run16 : Option (Grid 11) := box17503_11_gram1453_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1453_run16_eq : (box17503_11_gram1453_run8.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a943)) = box17503_11_gram1453_run16 := by decide +kernel

private def box17503_11_gram1453_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1453_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a251))).map Grid.toRows)
private def box17503_11_gram1453_run24 : Option (Grid 11) := box17503_11_gram1453_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1453_run24_eq : (box17503_11_gram1453_run16.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a251)) = box17503_11_gram1453_run24 := by decide +kernel

private def box17503_11_gram1453_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1453_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a251213042103210))).map Grid.toRows)
private def box17503_11_gram1453_run32 : Option (Grid 11) := box17503_11_gram1453_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1453_run32_eq : (box17503_11_gram1453_run24.bind (run row17503Orientation.signs 8 0x321032a882a521a4429392a1a251213042103210)) = box17503_11_gram1453_run32 := by decide +kernel

private def box17503_11_gram1453_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1453_run32.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_11_gram1453_run40 : Option (Grid 11) := box17503_11_gram1453_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1453_run40_eq : (box17503_11_gram1453_run32.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_11_gram1453_run40 := by decide +kernel

private theorem box17503_11_gram1453_run : box17503_11_gram1451_right.bind (run row17503Orientation.signs 42 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94384a1a381a081) = box17503_11_gram1453_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94384a1a381a081 box17503_11_gram1453_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a251 box17503_11_gram1453_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a943 box17503_11_gram1453_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a251 box17503_11_gram1453_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a882a521a4429392a1a251213042103210 box17503_11_gram1453_run32_eq (box17503_11_gram1453_run40_eq)))))

def box17503_11_gram1453 : Tree 11 := .close 42 0x321032a882a521a4429392a1a25121304210321093a832a8409882a58295905292a1a25150212130321095a832a882a58295a94392a1a25121a095a893a8a9434381a25121a093a851a850a8a94384a1a381a081
private theorem box17503_11_gram1453_checked : box17503_11_gram1453.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1451_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1453_run (by decide +kernel)

def box17503_11_gram1451 : Tree 11 := .split 5 0x54a14381a25151a884a1 8 10 (-68374803322186) box17503_11_gram1452 box17503_11_gram1453
private theorem box17503_11_gram1451_checked : box17503_11_gram1451.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1450_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1451_run box17503_11_gram1451_left_eq box17503_11_gram1451_right_eq box17503_11_gram1452_checked box17503_11_gram1453_checked

private def box17503_11_gram1454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1450_right.bind (run row17503Orientation.signs 8 0xa28582954351321095a854a192a1a251a941215093a853a891a851a850a891a451a4a381a081a941a031))).map Grid.toRows)
private def box17503_11_gram1454_run0 : Option (Grid 11) := box17503_11_gram1454_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1454_run0_eq : (box17503_11_gram1450_right.bind (run row17503Orientation.signs 8 0xa28582954351321095a854a192a1a251a941215093a853a891a851a850a891a451a4a381a081a941a031)) = box17503_11_gram1454_run0 := by decide +kernel

private def box17503_11_gram1454_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1454_run0.bind (run row17503Orientation.signs 8 0xa28582954351321095a854a192a1a251a941215093a853a891a8))).map Grid.toRows)
private def box17503_11_gram1454_run8 : Option (Grid 11) := box17503_11_gram1454_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1454_run8_eq : (box17503_11_gram1454_run0.bind (run row17503Orientation.signs 8 0xa28582954351321095a854a192a1a251a941215093a853a891a8)) = box17503_11_gram1454_run8 := by decide +kernel

private def box17503_11_gram1454_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1454_run8.bind (run row17503Orientation.signs 5 0xa28582954351321095a8))).map Grid.toRows)
private def box17503_11_gram1454_run16 : Option (Grid 11) := box17503_11_gram1454_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1454_run16_eq : (box17503_11_gram1454_run8.bind (run row17503Orientation.signs 5 0xa28582954351321095a8)) = box17503_11_gram1454_run16 := by decide +kernel

private theorem box17503_11_gram1454_run : box17503_11_gram1450_right.bind (run row17503Orientation.signs 21 0xa28582954351321095a854a192a1a251a941215093a853a891a851a850a891a451a4a381a081a941a031) = box17503_11_gram1454_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa28582954351321095a854a192a1a251a941215093a853a891a851a850a891a451a4a381a081a941a031 box17503_11_gram1454_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa28582954351321095a854a192a1a251a941215093a853a891a8 box17503_11_gram1454_run8_eq (box17503_11_gram1454_run16_eq))

private def box17503_11_gram1454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1454_run16 0 0 8 10 (-68374803322186) false).map Grid.toRows)
private def box17503_11_gram1454_left : Option (Grid 11) := box17503_11_gram1454_leftRows.map Grid.ofRows
private theorem box17503_11_gram1454_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1454_run16 0 0 8 10 (-68374803322186) false = box17503_11_gram1454_left := by decide +kernel

private def box17503_11_gram1454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1454_run16 0 0 8 10 (-68374803322186) true).map Grid.toRows)
private def box17503_11_gram1454_right : Option (Grid 11) := box17503_11_gram1454_rightRows.map Grid.ofRows
private theorem box17503_11_gram1454_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1454_run16 0 0 8 10 (-68374803322186) true = box17503_11_gram1454_right := by decide +kernel

private def box17503_11_gram1455_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1454_left.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a995a893a853a851a850a8a943a381a081))).map Grid.toRows)
private def box17503_11_gram1455_run0 : Option (Grid 11) := box17503_11_gram1455_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1455_run0_eq : (box17503_11_gram1454_left.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a995a893a853a851a850a8a943a381a081)) = box17503_11_gram1455_run0 := by decide +kernel

private def box17503_11_gram1455_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1455_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a9))).map Grid.toRows)
private def box17503_11_gram1455_run8 : Option (Grid 11) := box17503_11_gram1455_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1455_run8_eq : (box17503_11_gram1455_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a9)) = box17503_11_gram1455_run8 := by decide +kernel

private def box17503_11_gram1455_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1455_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295))).map Grid.toRows)
private def box17503_11_gram1455_run16 : Option (Grid 11) := box17503_11_gram1455_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1455_run16_eq : (box17503_11_gram1455_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321093a832a8429682a58295)) = box17503_11_gram1455_run16 := by decide +kernel

private def box17503_11_gram1455_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1455_run16.bind (run row17503Orientation.signs 6 0x321032542154429392a14351))).map Grid.toRows)
private def box17503_11_gram1455_run24 : Option (Grid 11) := box17503_11_gram1455_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1455_run24_eq : (box17503_11_gram1455_run16.bind (run row17503Orientation.signs 6 0x321032542154429392a14351)) = box17503_11_gram1455_run24 := by decide +kernel

private theorem box17503_11_gram1455_run : box17503_11_gram1454_left.bind (run row17503Orientation.signs 30 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a995a893a853a851a850a8a943a381a081) = box17503_11_gram1455_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a995a893a853a851a850a8a943a381a081 box17503_11_gram1455_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a9 box17503_11_gram1455_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321032542154429392a14351a2512130321093a832a8429682a58295 box17503_11_gram1455_run16_eq (box17503_11_gram1455_run24_eq)))

def box17503_11_gram1455 : Tree 11 := .close 30 0x321032542154429392a14351a2512130321093a832a8429682a58295a943924354a14351a2514251215064a995a893a853a851a850a8a943a381a081
private theorem box17503_11_gram1455_checked : box17503_11_gram1455.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1454_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1455_run (by decide +kernel)

private def box17503_11_gram1456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1454_right.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a893a853a892a851a882a5a285a381a081))).map Grid.toRows)
private def box17503_11_gram1456_run0 : Option (Grid 11) := box17503_11_gram1456_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1456_run0_eq : (box17503_11_gram1454_right.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a893a853a892a851a882a5a285a381a081)) = box17503_11_gram1456_run0 := by decide +kernel

private def box17503_11_gram1456_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1456_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a8))).map Grid.toRows)
private def box17503_11_gram1456_run8 : Option (Grid 11) := box17503_11_gram1456_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1456_run8_eq : (box17503_11_gram1456_run0.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a8)) = box17503_11_gram1456_run8 := by decide +kernel

private def box17503_11_gram1456_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1456_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a8))).map Grid.toRows)
private def box17503_11_gram1456_run16 : Option (Grid 11) := box17503_11_gram1456_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1456_run16_eq : (box17503_11_gram1456_run8.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a8)) = box17503_11_gram1456_run16 := by decide +kernel

private def box17503_11_gram1456_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1456_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285))).map Grid.toRows)
private def box17503_11_gram1456_run24 : Option (Grid 11) := box17503_11_gram1456_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1456_run24_eq : (box17503_11_gram1456_run16.bind (run row17503Orientation.signs 8 0xa291a2519251a94191802130321032a882a58295a285)) = box17503_11_gram1456_run24 := by decide +kernel

private def box17503_11_gram1456_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1456_run24.bind (run row17503Orientation.signs 3 0xa291a2519251))).map Grid.toRows)
private def box17503_11_gram1456_run32 : Option (Grid 11) := box17503_11_gram1456_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1456_run32_eq : (box17503_11_gram1456_run24.bind (run row17503Orientation.signs 3 0xa291a2519251)) = box17503_11_gram1456_run32 := by decide +kernel

private theorem box17503_11_gram1456_run : box17503_11_gram1454_right.bind (run row17503Orientation.signs 35 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a893a853a892a851a882a5a285a381a081) = box17503_11_gram1456_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a893a853a892a851a882a5a285a381a081 box17503_11_gram1456_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a8 box17503_11_gram1456_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a8 box17503_11_gram1456_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a2519251a94191802130321032a882a58295a285 box17503_11_gram1456_run24_eq (box17503_11_gram1456_run32_eq))))

def box17503_11_gram1456 : Tree 11 := .close 35 0xa291a2519251a94191802130321032a882a58295a285905292a1a251903150212130321095a832a88295a9434351a251503121a095a893a853a892a851a882a5a285a381a081
private theorem box17503_11_gram1456_checked : box17503_11_gram1456.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1454_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1456_run (by decide +kernel)

def box17503_11_gram1454 : Tree 11 := .split 21 0xa28582954351321095a854a192a1a251a941215093a853a891a851a850a891a451a4a381a081a941a031 8 10 (-68374803322186) box17503_11_gram1455 box17503_11_gram1456
private theorem box17503_11_gram1454_checked : box17503_11_gram1454.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1450_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1454_run box17503_11_gram1454_left_eq box17503_11_gram1454_right_eq box17503_11_gram1455_checked box17503_11_gram1456_checked

def box17503_11_gram1450 : Tree 11 := .split 10 0x954354a193814381503153a891a851a8a3818031 1 10 (130756380179380) box17503_11_gram1451 box17503_11_gram1454
private theorem box17503_11_gram1450_checked : box17503_11_gram1450.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1442_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1450_run box17503_11_gram1450_left_eq box17503_11_gram1450_right_eq box17503_11_gram1451_checked box17503_11_gram1454_checked

def box17503_11_gram1442 : Tree 11 := .split 2 0xa94191a8 1 8 (187267179800668) box17503_11_gram1443 box17503_11_gram1450
private theorem box17503_11_gram1442_checked : box17503_11_gram1442.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1441_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1442_run box17503_11_gram1442_left_eq box17503_11_gram1442_right_eq box17503_11_gram1443_checked box17503_11_gram1450_checked

private def box17503_11_gram1457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1441_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8))).map Grid.toRows)
private def box17503_11_gram1457_run0 : Option (Grid 11) := box17503_11_gram1457_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1457_run0_eq : (box17503_11_gram1441_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8)) = box17503_11_gram1457_run0 := by decide +kernel

private theorem box17503_11_gram1457_run : box17503_11_gram1441_right.bind (run row17503Orientation.signs 4 0x90319381a94191a8) = box17503_11_gram1457_run0 :=
  box17503_11_gram1457_run0_eq

private def box17503_11_gram1457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1457_run0 0 0 1 8 (187267179800668) false).map Grid.toRows)
private def box17503_11_gram1457_left : Option (Grid 11) := box17503_11_gram1457_leftRows.map Grid.ofRows
private theorem box17503_11_gram1457_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1457_run0 0 0 1 8 (187267179800668) false = box17503_11_gram1457_left := by decide +kernel

private def box17503_11_gram1457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1457_run0 0 0 1 8 (187267179800668) true).map Grid.toRows)
private def box17503_11_gram1457_right : Option (Grid 11) := box17503_11_gram1457_rightRows.map Grid.ofRows
private theorem box17503_11_gram1457_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1457_run0 0 0 1 8 (187267179800668) true = box17503_11_gram1457_right := by decide +kernel

private def box17503_11_gram1458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1457_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a14381a25193a853a851a884a1a3818031))).map Grid.toRows)
private def box17503_11_gram1458_run0 : Option (Grid 11) := box17503_11_gram1458_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1458_run0_eq : (box17503_11_gram1457_left.bind (run row17503Orientation.signs 8 0x93a8a943954354a14381a25193a853a851a884a1a3818031)) = box17503_11_gram1458_run0 := by decide +kernel

private def box17503_11_gram1458_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1458_run0.bind (run row17503Orientation.signs 4 0x93a8a943954354a1))).map Grid.toRows)
private def box17503_11_gram1458_run8 : Option (Grid 11) := box17503_11_gram1458_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1458_run8_eq : (box17503_11_gram1458_run0.bind (run row17503Orientation.signs 4 0x93a8a943954354a1)) = box17503_11_gram1458_run8 := by decide +kernel

private theorem box17503_11_gram1458_run : box17503_11_gram1457_left.bind (run row17503Orientation.signs 12 0x93a8a943954354a14381a25193a853a851a884a1a3818031) = box17503_11_gram1458_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a8a943954354a14381a25193a853a851a884a1a3818031 box17503_11_gram1458_run0_eq (box17503_11_gram1458_run8_eq)

private def box17503_11_gram1458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1458_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1458_left : Option (Grid 11) := box17503_11_gram1458_leftRows.map Grid.ofRows
private theorem box17503_11_gram1458_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1458_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1458_left := by decide +kernel

private def box17503_11_gram1458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1458_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1458_right : Option (Grid 11) := box17503_11_gram1458_rightRows.map Grid.ofRows
private theorem box17503_11_gram1458_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1458_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1458_right := by decide +kernel

private def box17503_11_gram1459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1458_left.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a8918487a3a94387a184a140a1a381a081a251))).map Grid.toRows)
private def box17503_11_gram1459_run0 : Option (Grid 11) := box17503_11_gram1459_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1459_run0_eq : (box17503_11_gram1458_left.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a8918487a3a94387a184a140a1a381a081a251)) = box17503_11_gram1459_run0 := by decide +kernel

private def box17503_11_gram1459_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1459_run0.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a89184))).map Grid.toRows)
private def box17503_11_gram1459_run8 : Option (Grid 11) := box17503_11_gram1459_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1459_run8_eq : (box17503_11_gram1459_run0.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a89184)) = box17503_11_gram1459_run8 := by decide +kernel

private def box17503_11_gram1459_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1459_run8.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a1))).map Grid.toRows)
private def box17503_11_gram1459_run16 : Option (Grid 11) := box17503_11_gram1459_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1459_run16_eq : (box17503_11_gram1459_run8.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a1)) = box17503_11_gram1459_run16 := by decide +kernel

private def box17503_11_gram1459_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1459_run16.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285))).map Grid.toRows)
private def box17503_11_gram1459_run24 : Option (Grid 11) := box17503_11_gram1459_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1459_run24_eq : (box17503_11_gram1459_run16.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285)) = box17503_11_gram1459_run24 := by decide +kernel

private def box17503_11_gram1459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1459_run24.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098))).map Grid.toRows)
private def box17503_11_gram1459_run32 : Option (Grid 11) := box17503_11_gram1459_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1459_run32_eq : (box17503_11_gram1459_run24.bind (run row17503Orientation.signs 8 0x1053509290a150a1a041a980a94091304098)) = box17503_11_gram1459_run32 := by decide +kernel

private def box17503_11_gram1459_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1459_run32.bind (run row17503Orientation.signs 1 0x1053))).map Grid.toRows)
private def box17503_11_gram1459_run40 : Option (Grid 11) := box17503_11_gram1459_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1459_run40_eq : (box17503_11_gram1459_run32.bind (run row17503Orientation.signs 1 0x1053)) = box17503_11_gram1459_run40 := by decide +kernel

private theorem box17503_11_gram1459_run : box17503_11_gram1458_left.bind (run row17503Orientation.signs 41 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a8918487a3a94387a184a140a1a381a081a251) = box17503_11_gram1459_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a8918487a3a94387a184a140a1a381a081a251 box17503_11_gram1459_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a89184 box17503_11_gram1459_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a1 box17503_11_gram1459_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285 box17503_11_gram1459_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x1053509290a150a1a041a980a94091304098 box17503_11_gram1459_run32_eq (box17503_11_gram1459_run40_eq)))))

def box17503_11_gram1459 : Tree 11 := .close 41 0x1053509290a150a1a041a980a94091304098927692859052725182a021a097a8a285928582a095a893a8a285a943904397a175a1438182a093a853a851a850a8918487a3a94387a184a140a1a381a081a251
private theorem box17503_11_gram1459_checked : box17503_11_gram1459.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1458_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1459_run (by decide +kernel)

private def box17503_11_gram1460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1458_right.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a853a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1460_run0 : Option (Grid 11) := box17503_11_gram1460_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1460_run0_eq : (box17503_11_gram1458_right.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a853a851a850a8a94384a140a1a381a081)) = box17503_11_gram1460_run0 := by decide +kernel

private def box17503_11_gram1460_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1460_run0.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a8))).map Grid.toRows)
private def box17503_11_gram1460_run8 : Option (Grid 11) := box17503_11_gram1460_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1460_run8_eq : (box17503_11_gram1460_run0.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a8)) = box17503_11_gram1460_run8 := by decide +kernel

private def box17503_11_gram1460_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1460_run8.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a285))).map Grid.toRows)
private def box17503_11_gram1460_run16 : Option (Grid 11) := box17503_11_gram1460_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1460_run16_eq : (box17503_11_gram1460_run8.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a285)) = box17503_11_gram1460_run16 := by decide +kernel

private def box17503_11_gram1460_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1460_run16.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8))).map Grid.toRows)
private def box17503_11_gram1460_run24 : Option (Grid 11) := box17503_11_gram1460_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1460_run24_eq : (box17503_11_gram1460_run16.bind (run row17503Orientation.signs 8 0x31203254215442934381849032404298409882959285905282a0849095a8)) = box17503_11_gram1460_run24 := by decide +kernel

private def box17503_11_gram1460_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1460_run24.bind (run row17503Orientation.signs 7 0x3120325421544293438184903240))).map Grid.toRows)
private def box17503_11_gram1460_run32 : Option (Grid 11) := box17503_11_gram1460_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1460_run32_eq : (box17503_11_gram1460_run24.bind (run row17503Orientation.signs 7 0x3120325421544293438184903240)) = box17503_11_gram1460_run32 := by decide +kernel

private theorem box17503_11_gram1460_run : box17503_11_gram1458_right.bind (run row17503Orientation.signs 39 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a853a851a850a8a94384a140a1a381a081) = box17503_11_gram1460_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a853a851a850a8a94384a140a1a381a081 box17503_11_gram1460_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a8 box17503_11_gram1460_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a285 box17503_11_gram1460_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x31203254215442934381849032404298409882959285905282a0849095a8 box17503_11_gram1460_run24_eq (box17503_11_gram1460_run32_eq))))

def box17503_11_gram1460 : Tree 11 := .close 39 0x31203254215442934381849032404298409882959285905282a0849095a8a2859285a943905282a095a893a8a2859285a943504354a1438182a095a893a853a851a850a8a94384a140a1a381a081
private theorem box17503_11_gram1460_checked : box17503_11_gram1460.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1458_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1460_run (by decide +kernel)

def box17503_11_gram1458 : Tree 11 := .split 12 0x93a8a943954354a14381a25193a853a851a884a1a3818031 1 10 (130756380179380) box17503_11_gram1459 box17503_11_gram1460
private theorem box17503_11_gram1458_checked : box17503_11_gram1458.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1457_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1458_run box17503_11_gram1458_left_eq box17503_11_gram1458_right_eq box17503_11_gram1459_checked box17503_11_gram1460_checked

private def box17503_11_gram1461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1457_right.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a884a1a3818031))).map Grid.toRows)
private def box17503_11_gram1461_run0 : Option (Grid 11) := box17503_11_gram1461_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1461_run0_eq : (box17503_11_gram1457_right.bind (run row17503Orientation.signs 8 0x954354a1438193a853a851a884a1a3818031)) = box17503_11_gram1461_run0 := by decide +kernel

private def box17503_11_gram1461_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1461_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_11_gram1461_run8 : Option (Grid 11) := box17503_11_gram1461_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1461_run8_eq : (box17503_11_gram1461_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_11_gram1461_run8 := by decide +kernel

private theorem box17503_11_gram1461_run : box17503_11_gram1457_right.bind (run row17503Orientation.signs 9 0x954354a1438193a853a851a884a1a3818031) = box17503_11_gram1461_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1438193a853a851a884a1a3818031 box17503_11_gram1461_run0_eq (box17503_11_gram1461_run8_eq)

private def box17503_11_gram1461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1461_run8 0 0 1 10 (130756380179380) false).map Grid.toRows)
private def box17503_11_gram1461_left : Option (Grid 11) := box17503_11_gram1461_leftRows.map Grid.ofRows
private theorem box17503_11_gram1461_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1461_run8 0 0 1 10 (130756380179380) false = box17503_11_gram1461_left := by decide +kernel

private def box17503_11_gram1461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1461_run8 0 0 1 10 (130756380179380) true).map Grid.toRows)
private def box17503_11_gram1461_right : Option (Grid 11) := box17503_11_gram1461_rightRows.map Grid.ofRows
private theorem box17503_11_gram1461_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1461_run8 0 0 1 10 (130756380179380) true = box17503_11_gram1461_right := by decide +kernel

private def box17503_11_gram1462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1461_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a9434381a251215051a850a884a1a381a081))).map Grid.toRows)
private def box17503_11_gram1462_run0 : Option (Grid 11) := box17503_11_gram1462_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1462_run0_eq : (box17503_11_gram1461_left.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a9434381a251215051a850a884a1a381a081)) = box17503_11_gram1462_run0 := by decide +kernel

private def box17503_11_gram1462_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1462_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a943))).map Grid.toRows)
private def box17503_11_gram1462_run8 : Option (Grid 11) := box17503_11_gram1462_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1462_run8_eq : (box17503_11_gram1462_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a943)) = box17503_11_gram1462_run8 := by decide +kernel

private def box17503_11_gram1462_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1462_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a285a25121a082959285))).map Grid.toRows)
private def box17503_11_gram1462_run16 : Option (Grid 11) := box17503_11_gram1462_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1462_run16_eq : (box17503_11_gram1462_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a0a285a25121a082959285)) = box17503_11_gram1462_run16 := by decide +kernel

private def box17503_11_gram1462_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1462_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_11_gram1462_run24 : Option (Grid 11) := box17503_11_gram1462_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1462_run24_eq : (box17503_11_gram1462_run16.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_11_gram1462_run24 := by decide +kernel

private theorem box17503_11_gram1462_run : box17503_11_gram1461_left.bind (run row17503Orientation.signs 27 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a9434381a251215051a850a884a1a381a081) = box17503_11_gram1462_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a9434381a251215051a850a884a1a381a081 box17503_11_gram1462_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a943 box17503_11_gram1462_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a25121a0a285a25121a082959285 box17503_11_gram1462_run16_eq (box17503_11_gram1462_run24_eq)))

private def box17503_11_gram1462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1462_run24 0 0 8 10 (-55898487950747) false).map Grid.toRows)
private def box17503_11_gram1462_left : Option (Grid 11) := box17503_11_gram1462_leftRows.map Grid.ofRows
private theorem box17503_11_gram1462_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1462_run24 0 0 8 10 (-55898487950747) false = box17503_11_gram1462_left := by decide +kernel

private def box17503_11_gram1462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1462_run24 0 0 8 10 (-55898487950747) true).map Grid.toRows)
private def box17503_11_gram1462_right : Option (Grid 11) := box17503_11_gram1462_rightRows.map Grid.ofRows
private theorem box17503_11_gram1462_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1462_run24 0 0 8 10 (-55898487950747) true = box17503_11_gram1462_right := by decide +kernel

private def box17503_11_gram1463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1462_left.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1463_run0 : Option (Grid 11) := box17503_11_gram1463_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run0_eq : (box17503_11_gram1462_left.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_11_gram1463_run0 := by decide +kernel

private def box17503_11_gram1463_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1463_run0.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a8))).map Grid.toRows)
private def box17503_11_gram1463_run8 : Option (Grid 11) := box17503_11_gram1463_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run8_eq : (box17503_11_gram1463_run0.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a8)) = box17503_11_gram1463_run8 := by decide +kernel

private def box17503_11_gram1463_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1463_run8.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a1))).map Grid.toRows)
private def box17503_11_gram1463_run16 : Option (Grid 11) := box17503_11_gram1463_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run16_eq : (box17503_11_gram1463_run8.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a1)) = box17503_11_gram1463_run16 := by decide +kernel

private def box17503_11_gram1463_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1463_run16.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8))).map Grid.toRows)
private def box17503_11_gram1463_run24 : Option (Grid 11) := box17503_11_gram1463_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run24_eq : (box17503_11_gram1463_run16.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8)) = box17503_11_gram1463_run24 := by decide +kernel

private def box17503_11_gram1463_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1463_run24.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a251))).map Grid.toRows)
private def box17503_11_gram1463_run32 : Option (Grid 11) := box17503_11_gram1463_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run32_eq : (box17503_11_gram1463_run24.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a251)) = box17503_11_gram1463_run32 := by decide +kernel

private def box17503_11_gram1463_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1463_run32.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a2803210))).map Grid.toRows)
private def box17503_11_gram1463_run40 : Option (Grid 11) := box17503_11_gram1463_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run40_eq : (box17503_11_gram1463_run32.bind (run row17503Orientation.signs 8 0x205442935092905292a1502121a0a2803210)) = box17503_11_gram1463_run40 := by decide +kernel

private def box17503_11_gram1463_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1463_run40.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_11_gram1463_run48 : Option (Grid 11) := box17503_11_gram1463_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1463_run48_eq : (box17503_11_gram1463_run40.bind (run row17503Orientation.signs 1 0x2054)) = box17503_11_gram1463_run48 := by decide +kernel

private theorem box17503_11_gram1463_run : box17503_11_gram1462_left.bind (run row17503Orientation.signs 49 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_11_gram1463_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_11_gram1463_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a8 box17503_11_gram1463_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a1 box17503_11_gram1463_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8 box17503_11_gram1463_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a251 box17503_11_gram1463_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x205442935092905292a1502121a0a2803210 box17503_11_gram1463_run40_eq (box17503_11_gram1463_run48_eq))))))

def box17503_11_gram1463 : Tree 11 := .close 49 0x205442935092905292a1502121a0a280321082a995a893a88295a28592859184a2514251a941a04121a084909180913095a8409882a58295a9439043905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_11_gram1463_checked : box17503_11_gram1463.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1462_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1463_run (by decide +kernel)

private def box17503_11_gram1464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1462_right.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a285918487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1464_run0 : Option (Grid 11) := box17503_11_gram1464_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run0_eq : (box17503_11_gram1462_right.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a285918487a3a94384a140a1a381a081a25121a0)) = box17503_11_gram1464_run0 := by decide +kernel

private def box17503_11_gram1464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1464_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a2859184))).map Grid.toRows)
private def box17503_11_gram1464_run8 : Option (Grid 11) := box17503_11_gram1464_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run8_eq : (box17503_11_gram1464_run0.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a2859184)) = box17503_11_gram1464_run8 := by decide +kernel

private def box17503_11_gram1464_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1464_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a8))).map Grid.toRows)
private def box17503_11_gram1464_run16 : Option (Grid 11) := box17503_11_gram1464_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run16_eq : (box17503_11_gram1464_run8.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a8)) = box17503_11_gram1464_run16 := by decide +kernel

private def box17503_11_gram1464_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1464_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a94390439052))).map Grid.toRows)
private def box17503_11_gram1464_run24 : Option (Grid 11) := box17503_11_gram1464_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run24_eq : (box17503_11_gram1464_run16.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a94390439052)) = box17503_11_gram1464_run24 := by decide +kernel

private def box17503_11_gram1464_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1464_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a9803240914043104210))).map Grid.toRows)
private def box17503_11_gram1464_run32 : Option (Grid 11) := box17503_11_gram1464_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run32_eq : (box17503_11_gram1464_run24.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251a941a04121a0a9803240914043104210)) = box17503_11_gram1464_run32 := by decide +kernel

private def box17503_11_gram1464_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1464_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251))).map Grid.toRows)
private def box17503_11_gram1464_run40 : Option (Grid 11) := box17503_11_gram1464_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run40_eq : (box17503_11_gram1464_run32.bind (run row17503Orientation.signs 8 0x205442935043509292a150a1a271a2514251)) = box17503_11_gram1464_run40 := by decide +kernel

private def box17503_11_gram1464_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1464_run40.bind (run row17503Orientation.signs 1 0x2054))).map Grid.toRows)
private def box17503_11_gram1464_run48 : Option (Grid 11) := box17503_11_gram1464_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1464_run48_eq : (box17503_11_gram1464_run40.bind (run row17503Orientation.signs 1 0x2054)) = box17503_11_gram1464_run48 := by decide +kernel

private theorem box17503_11_gram1464_run : box17503_11_gram1462_right.bind (run row17503Orientation.signs 49 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a285918487a3a94384a140a1a381a081a25121a0) = box17503_11_gram1464_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a285918487a3a94384a140a1a381a081a25121a0 box17503_11_gram1464_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a2859184 box17503_11_gram1464_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a8 box17503_11_gram1464_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a94390439052 box17503_11_gram1464_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x205442935043509292a150a1a271a2514251a941a04121a0a9803240914043104210 box17503_11_gram1464_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x205442935043509292a150a1a271a2514251 box17503_11_gram1464_run40_eq (box17503_11_gram1464_run48_eq))))))

def box17503_11_gram1464 : Tree 11 := .close 49 0x205442935043509292a150a1a271a2514251a941a04121a0a980324091404310421093a8a098409872969285a9439043905254a192a14381a251503182a021a097a895a893a853a891a851a850a8a285918487a3a94384a140a1a381a081a25121a0
private theorem box17503_11_gram1464_checked : box17503_11_gram1464.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1462_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1464_run (by decide +kernel)

def box17503_11_gram1462 : Tree 11 := .split 27 0xa25121a0a25121a0a25121a0a285a25121a082959285a25182a021a095a893a8a94393a8a9434381a251215051a850a884a1a381a081 8 10 (-55898487950747) box17503_11_gram1463 box17503_11_gram1464
private theorem box17503_11_gram1462_checked : box17503_11_gram1462.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1461_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1462_run box17503_11_gram1462_left_eq box17503_11_gram1462_right_eq box17503_11_gram1463_checked box17503_11_gram1464_checked

private def box17503_11_gram1465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1461_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a25193a851a891a451a4a94384a1a381a081))).map Grid.toRows)
private def box17503_11_gram1465_run0 : Option (Grid 11) := box17503_11_gram1465_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1465_run0_eq : (box17503_11_gram1461_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a25193a851a891a451a4a94384a1a381a081)) = box17503_11_gram1465_run0 := by decide +kernel

private def box17503_11_gram1465_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1465_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a251))).map Grid.toRows)
private def box17503_11_gram1465_run8 : Option (Grid 11) := box17503_11_gram1465_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1465_run8_eq : (box17503_11_gram1465_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a251)) = box17503_11_gram1465_run8 := by decide +kernel

private def box17503_11_gram1465_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1465_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295928595a893a882a5))).map Grid.toRows)
private def box17503_11_gram1465_run16 : Option (Grid 11) := box17503_11_gram1465_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1465_run16_eq : (box17503_11_gram1465_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285a25121a08295928595a893a882a5)) = box17503_11_gram1465_run16 := by decide +kernel

private def box17503_11_gram1465_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1465_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_11_gram1465_run24 : Option (Grid 11) := box17503_11_gram1465_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1465_run24_eq : (box17503_11_gram1465_run16.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_11_gram1465_run24 := by decide +kernel

private theorem box17503_11_gram1465_run : box17503_11_gram1461_right.bind (run row17503Orientation.signs 28 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a25193a851a891a451a4a94384a1a381a081) = box17503_11_gram1465_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a25193a851a891a451a4a94384a1a381a081 box17503_11_gram1465_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a251 box17503_11_gram1465_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a285a25121a08295928595a893a882a5 box17503_11_gram1465_run16_eq (box17503_11_gram1465_run24_eq)))

private def box17503_11_gram1465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1465_run24 0 0 8 10 (-55898487950747) false).map Grid.toRows)
private def box17503_11_gram1465_left : Option (Grid 11) := box17503_11_gram1465_leftRows.map Grid.ofRows
private theorem box17503_11_gram1465_left_eq : splitChild? row17503Orientation.signs box17503_11_gram1465_run24 0 0 8 10 (-55898487950747) false = box17503_11_gram1465_left := by decide +kernel

private def box17503_11_gram1465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_11_gram1465_run24 0 0 8 10 (-55898487950747) true).map Grid.toRows)
private def box17503_11_gram1465_right : Option (Grid 11) := box17503_11_gram1465_rightRows.map Grid.ofRows
private theorem box17503_11_gram1465_right_eq : splitChild? row17503Orientation.signs box17503_11_gram1465_run24 0 0 8 10 (-55898487950747) true = box17503_11_gram1465_right := by decide +kernel

private def box17503_11_gram1466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1465_left.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a851a8a285a94340a1a381a081a25121a0))).map Grid.toRows)
private def box17503_11_gram1466_run0 : Option (Grid 11) := box17503_11_gram1466_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run0_eq : (box17503_11_gram1465_left.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a851a8a285a94340a1a381a081a25121a0)) = box17503_11_gram1466_run0 := by decide +kernel

private def box17503_11_gram1466_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1466_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a8))).map Grid.toRows)
private def box17503_11_gram1466_run8 : Option (Grid 11) := box17503_11_gram1466_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run8_eq : (box17503_11_gram1466_run0.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a8)) = box17503_11_gram1466_run8 := by decide +kernel

private def box17503_11_gram1466_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1466_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351))).map Grid.toRows)
private def box17503_11_gram1466_run16 : Option (Grid 11) := box17503_11_gram1466_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run16_eq : (box17503_11_gram1466_run8.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351)) = box17503_11_gram1466_run16 := by decide +kernel

private def box17503_11_gram1466_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1466_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a85098))).map Grid.toRows)
private def box17503_11_gram1466_run24 : Option (Grid 11) := box17503_11_gram1466_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run24_eq : (box17503_11_gram1466_run16.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a85098)) = box17503_11_gram1466_run24 := by decide +kernel

private def box17503_11_gram1466_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1466_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351))).map Grid.toRows)
private def box17503_11_gram1466_run32 : Option (Grid 11) := box17503_11_gram1466_run32Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run32_eq : (box17503_11_gram1466_run24.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351)) = box17503_11_gram1466_run32 := by decide +kernel

private def box17503_11_gram1466_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1466_run32.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8))).map Grid.toRows)
private def box17503_11_gram1466_run40 : Option (Grid 11) := box17503_11_gram1466_run40Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run40_eq : (box17503_11_gram1466_run32.bind (run row17503Orientation.signs 8 0x20544293509292a142a1a251a94190415021918021304310321093a832a8)) = box17503_11_gram1466_run40 := by decide +kernel

private def box17503_11_gram1466_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1466_run40.bind (run row17503Orientation.signs 7 0x20544293509292a142a1a251a941))).map Grid.toRows)
private def box17503_11_gram1466_run48 : Option (Grid 11) := box17503_11_gram1466_run48Rows.map Grid.ofRows
private theorem box17503_11_gram1466_run48_eq : (box17503_11_gram1466_run40.bind (run row17503Orientation.signs 7 0x20544293509292a142a1a251a941)) = box17503_11_gram1466_run48 := by decide +kernel

private theorem box17503_11_gram1466_run : box17503_11_gram1465_left.bind (run row17503Orientation.signs 55 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a851a8a285a94340a1a381a081a25121a0) = box17503_11_gram1466_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a851a8a285a94340a1a381a081a25121a0 box17503_11_gram1466_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a8 box17503_11_gram1466_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351 box17503_11_gram1466_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a85098 box17503_11_gram1466_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351 box17503_11_gram1466_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x20544293509292a142a1a251a94190415021918021304310321093a832a8 box17503_11_gram1466_run40_eq (box17503_11_gram1466_run48_eq))))))

def box17503_11_gram1466 : Tree 11 := .close 55 0x20544293509292a142a1a251a94190415021918021304310321093a832a8409882a58295a285a943905292a14351a25150212130321095a893a832a8509882a58295a9439043905254a192a14351a2514251503121a095a893a853a891a851a8a285a94340a1a381a081a25121a0
private theorem box17503_11_gram1466_checked : box17503_11_gram1466.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1465_left = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1466_run (by decide +kernel)

private def box17503_11_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1465_right.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_11_gram1467_run0 : Option (Grid 11) := box17503_11_gram1467_run0Rows.map Grid.ofRows
private theorem box17503_11_gram1467_run0_eq : (box17503_11_gram1465_right.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081)) = box17503_11_gram1467_run0 := by decide +kernel

private def box17503_11_gram1467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1467_run0.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a8))).map Grid.toRows)
private def box17503_11_gram1467_run8 : Option (Grid 11) := box17503_11_gram1467_run8Rows.map Grid.ofRows
private theorem box17503_11_gram1467_run8_eq : (box17503_11_gram1467_run0.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a8)) = box17503_11_gram1467_run8 := by decide +kernel

private def box17503_11_gram1467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1467_run8.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a1))).map Grid.toRows)
private def box17503_11_gram1467_run16 : Option (Grid 11) := box17503_11_gram1467_run16Rows.map Grid.ofRows
private theorem box17503_11_gram1467_run16_eq : (box17503_11_gram1467_run8.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a1)) = box17503_11_gram1467_run16 := by decide +kernel

private def box17503_11_gram1467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_11_gram1467_run16.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a04310))).map Grid.toRows)
private def box17503_11_gram1467_run24 : Option (Grid 11) := box17503_11_gram1467_run24Rows.map Grid.ofRows
private theorem box17503_11_gram1467_run24_eq : (box17503_11_gram1467_run16.bind (run row17503Orientation.signs 8 0x32103254215442939243425121a04310)) = box17503_11_gram1467_run24 := by decide +kernel

private theorem box17503_11_gram1467_run : box17503_11_gram1465_right.bind (run row17503Orientation.signs 32 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081) = box17503_11_gram1467_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081 box17503_11_gram1467_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a8 box17503_11_gram1467_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x32103254215442939243425121a0431042103210a0984098a943905254a192a1 box17503_11_gram1467_run16_eq (box17503_11_gram1467_run24_eq)))

def box17503_11_gram1467 : Tree 11 := .close 32 0x32103254215442939243425121a0431042103210a0984098a943905254a192a14381a251503121a095a893a853a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_11_gram1467_checked : box17503_11_gram1467.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1465_right = true :=
  Tree.checkToFrom_close_eq box17503_11_gram1467_run (by decide +kernel)

def box17503_11_gram1465 : Tree 11 := .split 28 0xa25121a0a25121a0a285a25121a08295928595a893a882a5a943a25121a093a8a94354a14381a25193a851a891a451a4a94384a1a381a081 8 10 (-55898487950747) box17503_11_gram1466 box17503_11_gram1467
private theorem box17503_11_gram1465_checked : box17503_11_gram1465.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1461_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1465_run box17503_11_gram1465_left_eq box17503_11_gram1465_right_eq box17503_11_gram1466_checked box17503_11_gram1467_checked

def box17503_11_gram1461 : Tree 11 := .split 9 0x954354a1438193a853a851a884a1a3818031 1 10 (130756380179380) box17503_11_gram1462 box17503_11_gram1465
private theorem box17503_11_gram1461_checked : box17503_11_gram1461.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1457_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1461_run box17503_11_gram1461_left_eq box17503_11_gram1461_right_eq box17503_11_gram1462_checked box17503_11_gram1465_checked

def box17503_11_gram1457 : Tree 11 := .split 4 0x90319381a94191a8 1 8 (187267179800668) box17503_11_gram1458 box17503_11_gram1461
private theorem box17503_11_gram1457_checked : box17503_11_gram1457.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1441_right = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1457_run box17503_11_gram1457_left_eq box17503_11_gram1457_right_eq box17503_11_gram1458_checked box17503_11_gram1461_checked

def box17503_11_gram1441 : Tree 11 := .split 0 0x0 8 10 (-62136645636466) box17503_11_gram1442 box17503_11_gram1457
theorem box17503_11_gram1441_checked : box17503_11_gram1441.checkToFrom row17503Orientation.signs (fun _ => false) box17503_11_gram1440_left = true :=
  Tree.checkToFrom_split_eq box17503_11_gram1441_run box17503_11_gram1441_left_eq box17503_11_gram1441_right_eq box17503_11_gram1442_checked box17503_11_gram1457_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
