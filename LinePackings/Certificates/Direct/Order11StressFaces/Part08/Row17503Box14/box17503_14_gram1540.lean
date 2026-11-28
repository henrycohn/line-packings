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
private theorem box17503_14_gram1540_run : box17503_14_gram1522_right.bind (run row17503Orientation.signs 0 0x0) = box17503_14_gram1522_right :=
  run_from_zero row17503Orientation.signs 0 box17503_14_gram1522_right

private def box17503_14_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1522_right 0 0 1 8 (188687280159868) false).map Grid.toRows)
private def box17503_14_gram1540_left : Option (Grid 11) := box17503_14_gram1540_leftRows.map Grid.ofRows
private theorem box17503_14_gram1540_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1522_right 0 0 1 8 (188687280159868) false = box17503_14_gram1540_left := by decide +kernel

private def box17503_14_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1522_right 0 0 1 8 (188687280159868) true).map Grid.toRows)
private def box17503_14_gram1540_right : Option (Grid 11) := box17503_14_gram1540_rightRows.map Grid.ofRows
private theorem box17503_14_gram1540_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1522_right 0 0 1 8 (188687280159868) true = box17503_14_gram1540_right := by decide +kernel

private def box17503_14_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1540_left.bind (run row17503Orientation.signs 8 0x7451954375a154a14381903153a851a884a1a3818031))).map Grid.toRows)
private def box17503_14_gram1541_run0 : Option (Grid 11) := box17503_14_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1541_run0_eq : (box17503_14_gram1540_left.bind (run row17503Orientation.signs 8 0x7451954375a154a14381903153a851a884a1a3818031)) = box17503_14_gram1541_run0 := by decide +kernel

private def box17503_14_gram1541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1541_run0.bind (run row17503Orientation.signs 3 0x7451954375a1))).map Grid.toRows)
private def box17503_14_gram1541_run8 : Option (Grid 11) := box17503_14_gram1541_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1541_run8_eq : (box17503_14_gram1541_run0.bind (run row17503Orientation.signs 3 0x7451954375a1)) = box17503_14_gram1541_run8 := by decide +kernel

private theorem box17503_14_gram1541_run : box17503_14_gram1540_left.bind (run row17503Orientation.signs 11 0x7451954375a154a14381903153a851a884a1a3818031) = box17503_14_gram1541_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x7451954375a154a14381903153a851a884a1a3818031 box17503_14_gram1541_run0_eq (box17503_14_gram1541_run8_eq)

private def box17503_14_gram1541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1541_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1541_left : Option (Grid 11) := box17503_14_gram1541_leftRows.map Grid.ofRows
private theorem box17503_14_gram1541_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1541_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1541_left := by decide +kernel

private def box17503_14_gram1541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1541_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1541_right : Option (Grid 11) := box17503_14_gram1541_rightRows.map Grid.ofRows
private theorem box17503_14_gram1541_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1541_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1541_right := by decide +kernel

private def box17503_14_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1541_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943438193a851a884a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_14_gram1542_run0 : Option (Grid 11) := box17503_14_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1542_run0_eq : (box17503_14_gram1541_left.bind (run row17503Orientation.signs 8 0xa25121a093a8a943438193a851a884a1a381a081a251a941a031)) = box17503_14_gram1542_run0 := by decide +kernel

private def box17503_14_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1542_run0.bind (run row17503Orientation.signs 5 0xa25121a093a8a9434381))).map Grid.toRows)
private def box17503_14_gram1542_run8 : Option (Grid 11) := box17503_14_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1542_run8_eq : (box17503_14_gram1542_run0.bind (run row17503Orientation.signs 5 0xa25121a093a8a9434381)) = box17503_14_gram1542_run8 := by decide +kernel

private theorem box17503_14_gram1542_run : box17503_14_gram1541_left.bind (run row17503Orientation.signs 13 0xa25121a093a8a943438193a851a884a1a381a081a251a941a031) = box17503_14_gram1542_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a093a8a943438193a851a884a1a381a081a251a941a031 box17503_14_gram1542_run0_eq (box17503_14_gram1542_run8_eq)

private def box17503_14_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1542_run8 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1542_left : Option (Grid 11) := box17503_14_gram1542_leftRows.map Grid.ofRows
private theorem box17503_14_gram1542_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1542_run8 0 0 8 10 (-83546809029229) false = box17503_14_gram1542_left := by decide +kernel

private def box17503_14_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1542_run8 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1542_right : Option (Grid 11) := box17503_14_gram1542_rightRows.map Grid.ofRows
private theorem box17503_14_gram1542_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1542_run8 0 0 8 10 (-83546809029229) true = box17503_14_gram1542_right := by decide +kernel

private def box17503_14_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1542_left.bind (run row17503Orientation.signs 8 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251a94121a091a851a887a384a1a381a081))).map Grid.toRows)
private def box17503_14_gram1543_run0 : Option (Grid 11) := box17503_14_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1543_run0_eq : (box17503_14_gram1542_left.bind (run row17503Orientation.signs 8 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251a94121a091a851a887a384a1a381a081)) = box17503_14_gram1543_run0 := by decide +kernel

private def box17503_14_gram1543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1543_run0.bind (run row17503Orientation.signs 8 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251))).map Grid.toRows)
private def box17503_14_gram1543_run8 : Option (Grid 11) := box17503_14_gram1543_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1543_run8_eq : (box17503_14_gram1543_run0.bind (run row17503Orientation.signs 8 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251)) = box17503_14_gram1543_run8 := by decide +kernel

private def box17503_14_gram1543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1543_run8.bind (run row17503Orientation.signs 8 0x93a8a94392a1a251725121a093a8a943))).map Grid.toRows)
private def box17503_14_gram1543_run16 : Option (Grid 11) := box17503_14_gram1543_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1543_run16_eq : (box17503_14_gram1543_run8.bind (run row17503Orientation.signs 8 0x93a8a94392a1a251725121a093a8a943)) = box17503_14_gram1543_run16 := by decide +kernel

private theorem box17503_14_gram1543_run : box17503_14_gram1542_left.bind (run row17503Orientation.signs 24 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251a94121a091a851a887a384a1a381a081) = box17503_14_gram1543_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251a94121a091a851a887a384a1a381a081 box17503_14_gram1543_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251 box17503_14_gram1543_run8_eq (box17503_14_gram1543_run16_eq))

private def box17503_14_gram1543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1543_run16 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram1543_left : Option (Grid 11) := box17503_14_gram1543_leftRows.map Grid.ofRows
private theorem box17503_14_gram1543_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1543_run16 0 0 1 8 (182698065279661) false = box17503_14_gram1543_left := by decide +kernel

private def box17503_14_gram1543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1543_run16 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram1543_right : Option (Grid 11) := box17503_14_gram1543_rightRows.map Grid.ofRows
private theorem box17503_14_gram1543_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1543_run16 0 0 1 8 (182698065279661) true = box17503_14_gram1543_right := by decide +kernel

private def box17503_14_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1543_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381))).map Grid.toRows)
private def box17503_14_gram1544_run0 : Option (Grid 11) := box17503_14_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1544_run0_eq : (box17503_14_gram1543_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276918497a3a94384a1a3814381)) = box17503_14_gram1544_run0 := by decide +kernel

private def box17503_14_gram1544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1544_run0.bind (run row17503Orientation.signs 3 0x321032a921a9))).map Grid.toRows)
private def box17503_14_gram1544_run8 : Option (Grid 11) := box17503_14_gram1544_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1544_run8_eq : (box17503_14_gram1544_run0.bind (run row17503Orientation.signs 3 0x321032a921a9)) = box17503_14_gram1544_run8 := by decide +kernel

private theorem box17503_14_gram1544_run : box17503_14_gram1543_left.bind (run row17503Orientation.signs 11 0x321032a921a993a89276918497a3a94384a1a3814381) = box17503_14_gram1544_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x321032a921a993a89276918497a3a94384a1a3814381 box17503_14_gram1544_run0_eq (box17503_14_gram1544_run8_eq)

def box17503_14_gram1544 : Tree 11 := .close 11 0x321032a921a993a89276918497a3a94384a1a3814381
private theorem box17503_14_gram1544_checked : box17503_14_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1543_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1544_run (by decide +kernel)

private def box17503_14_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1543_right.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a184a170a140a1a3814381a08180313210))).map Grid.toRows)
private def box17503_14_gram1545_run0 : Option (Grid 11) := box17503_14_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1545_run0_eq : (box17503_14_gram1543_right.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a184a170a140a1a3814381a08180313210)) = box17503_14_gram1545_run0 := by decide +kernel

private def box17503_14_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1545_run0.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a1))).map Grid.toRows)
private def box17503_14_gram1545_run8 : Option (Grid 11) := box17503_14_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1545_run8_eq : (box17503_14_gram1545_run0.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a1)) = box17503_14_gram1545_run8 := by decide +kernel

private def box17503_14_gram1545_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1545_run8.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a872969276))).map Grid.toRows)
private def box17503_14_gram1545_run16 : Option (Grid 11) := box17503_14_gram1545_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1545_run16_eq : (box17503_14_gram1545_run8.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a872969276)) = box17503_14_gram1545_run16 := by decide +kernel

private def box17503_14_gram1545_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1545_run16.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a8))).map Grid.toRows)
private def box17503_14_gram1545_run24 : Option (Grid 11) := box17503_14_gram1545_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1545_run24_eq : (box17503_14_gram1545_run16.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a8)) = box17503_14_gram1545_run24 := by decide +kernel

private def box17503_14_gram1545_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1545_run24.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a1))).map Grid.toRows)
private def box17503_14_gram1545_run32 : Option (Grid 11) := box17503_14_gram1545_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1545_run32_eq : (box17503_14_gram1545_run24.bind (run row17503Orientation.signs 8 0x60546453654365926092509263726072905254a1)) = box17503_14_gram1545_run32 := by decide +kernel

private def box17503_14_gram1545_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1545_run32.bind (run row17503Orientation.signs 2 0x60546453))).map Grid.toRows)
private def box17503_14_gram1545_run40 : Option (Grid 11) := box17503_14_gram1545_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1545_run40_eq : (box17503_14_gram1545_run32.bind (run row17503Orientation.signs 2 0x60546453)) = box17503_14_gram1545_run40 := by decide +kernel

private theorem box17503_14_gram1545_run : box17503_14_gram1543_right.bind (run row17503Orientation.signs 42 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a184a170a140a1a3814381a08180313210) = box17503_14_gram1545_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a184a170a140a1a3814381a08180313210 box17503_14_gram1545_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a1 box17503_14_gram1545_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a872969276 box17503_14_gram1545_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a8 box17503_14_gram1545_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x60546453654365926092509263726072905254a1 box17503_14_gram1545_run32_eq (box17503_14_gram1545_run40_eq)))))

def box17503_14_gram1545 : Tree 11 := .close 42 0x60546453654365926092509263726072905254a192a14381a25172515021213032a995a875a893a853a891a851a850a8729692769184908497a387a371837083a94387a184a170a140a1a3814381a08180313210
private theorem box17503_14_gram1545_checked : box17503_14_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1543_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1545_run (by decide +kernel)

def box17503_14_gram1543 : Tree 11 := .split 24 0x93a8a94392a1a251725121a093a8a943a25121a0a25121a093a875a14381a251a94121a091a851a887a384a1a381a081 1 8 (182698065279661) box17503_14_gram1544 box17503_14_gram1545
private theorem box17503_14_gram1543_checked : box17503_14_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1542_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1543_run box17503_14_gram1543_left_eq box17503_14_gram1543_right_eq box17503_14_gram1544_checked box17503_14_gram1545_checked

private def box17503_14_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1542_right.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1546_run0 : Option (Grid 11) := box17503_14_gram1546_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run0_eq : (box17503_14_gram1542_right.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081a25121a0)) = box17503_14_gram1546_run0 := by decide +kernel

private def box17503_14_gram1546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1546_run0.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a891849084))).map Grid.toRows)
private def box17503_14_gram1546_run8 : Option (Grid 11) := box17503_14_gram1546_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run8_eq : (box17503_14_gram1546_run0.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a891849084)) = box17503_14_gram1546_run8 := by decide +kernel

private def box17503_14_gram1546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1546_run8.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a251))).map Grid.toRows)
private def box17503_14_gram1546_run16 : Option (Grid 11) := box17503_14_gram1546_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run16_eq : (box17503_14_gram1546_run8.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a251)) = box17503_14_gram1546_run16 := by decide +kernel

private def box17503_14_gram1546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1546_run16.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a2517251))).map Grid.toRows)
private def box17503_14_gram1546_run24 : Option (Grid 11) := box17503_14_gram1546_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run24_eq : (box17503_14_gram1546_run16.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a2517251)) = box17503_14_gram1546_run24 := by decide +kernel

private def box17503_14_gram1546_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1546_run24.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a25172515021))).map Grid.toRows)
private def box17503_14_gram1546_run32 : Option (Grid 11) := box17503_14_gram1546_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run32_eq : (box17503_14_gram1546_run24.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a25172515021)) = box17503_14_gram1546_run32 := by decide +kernel

private def box17503_14_gram1546_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1546_run32.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a842989276))).map Grid.toRows)
private def box17503_14_gram1546_run40 : Option (Grid 11) := box17503_14_gram1546_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run40_eq : (box17503_14_gram1546_run32.bind (run row17503Orientation.signs 8 0x312021a43254429392a1a94121a09180321093a842989276)) = box17503_14_gram1546_run40 := by decide +kernel

private def box17503_14_gram1546_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1546_run40.bind (run row17503Orientation.signs 4 0x312021a432544293))).map Grid.toRows)
private def box17503_14_gram1546_run48 : Option (Grid 11) := box17503_14_gram1546_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1546_run48_eq : (box17503_14_gram1546_run40.bind (run row17503Orientation.signs 4 0x312021a432544293)) = box17503_14_gram1546_run48 := by decide +kernel

private theorem box17503_14_gram1546_run : box17503_14_gram1542_right.bind (run row17503Orientation.signs 52 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081a25121a0) = box17503_14_gram1546_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081a25121a0 box17503_14_gram1546_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a891849084 box17503_14_gram1546_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a251 box17503_14_gram1546_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a2517251 box17503_14_gram1546_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a25172515021 box17503_14_gram1546_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x312021a43254429392a1a94121a09180321093a842989276 box17503_14_gram1546_run40_eq (box17503_14_gram1546_run48_eq))))))

def box17503_14_gram1546 : Tree 11 := .close 52 0x312021a43254429392a1a94121a09180321093a84298927682a58295a943905292a1a2517251502121a097a895a893a89276a943a251725121a097a893a8a94375a154a14381a25121a093a853a891a851a850a89184908487a3a94384a140a1a381a081a25121a0
private theorem box17503_14_gram1546_checked : box17503_14_gram1546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1542_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1546_run (by decide +kernel)

def box17503_14_gram1542 : Tree 11 := .split 13 0xa25121a093a8a943438193a851a884a1a381a081a251a941a031 8 10 (-83546809029229) box17503_14_gram1543 box17503_14_gram1546
private theorem box17503_14_gram1542_checked : box17503_14_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1541_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1542_run box17503_14_gram1542_left_eq box17503_14_gram1542_right_eq box17503_14_gram1543_checked box17503_14_gram1546_checked

private def box17503_14_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1541_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25151a891a4908484a174a140a1a081a031))).map Grid.toRows)
private def box17503_14_gram1547_run0 : Option (Grid 11) := box17503_14_gram1547_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1547_run0_eq : (box17503_14_gram1541_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25151a891a4908484a174a140a1a081a031)) = box17503_14_gram1547_run0 := by decide +kernel

private def box17503_14_gram1547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1547_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251))).map Grid.toRows)
private def box17503_14_gram1547_run8 : Option (Grid 11) := box17503_14_gram1547_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1547_run8_eq : (box17503_14_gram1547_run0.bind (run row17503Orientation.signs 5 0xa25121a0a25121a0a251)) = box17503_14_gram1547_run8 := by decide +kernel

private theorem box17503_14_gram1547_run : box17503_14_gram1541_right.bind (run row17503Orientation.signs 13 0xa25121a0a25121a0a25151a891a4908484a174a140a1a081a031) = box17503_14_gram1547_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa25121a0a25121a0a25151a891a4908484a174a140a1a081a031 box17503_14_gram1547_run0_eq (box17503_14_gram1547_run8_eq)

private def box17503_14_gram1547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1547_run8 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1547_left : Option (Grid 11) := box17503_14_gram1547_leftRows.map Grid.ofRows
private theorem box17503_14_gram1547_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1547_run8 0 0 8 10 (-83546809029229) false = box17503_14_gram1547_left := by decide +kernel

private def box17503_14_gram1547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1547_run8 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1547_right : Option (Grid 11) := box17503_14_gram1547_rightRows.map Grid.ofRows
private theorem box17503_14_gram1547_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1547_run8 0 0 8 10 (-83546809029229) true = box17503_14_gram1547_right := by decide +kernel

private def box17503_14_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1547_left.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a053a891a851a840a1a381a081a25121a0))).map Grid.toRows)
private def box17503_14_gram1548_run0 : Option (Grid 11) := box17503_14_gram1548_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run0_eq : (box17503_14_gram1547_left.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a053a891a851a840a1a381a081a25121a0)) = box17503_14_gram1548_run0 := by decide +kernel

private def box17503_14_gram1548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run0.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a0))).map Grid.toRows)
private def box17503_14_gram1548_run8 : Option (Grid 11) := box17503_14_gram1548_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run8_eq : (box17503_14_gram1548_run0.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a0)) = box17503_14_gram1548_run8 := by decide +kernel

private def box17503_14_gram1548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run8.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130))).map Grid.toRows)
private def box17503_14_gram1548_run16 : Option (Grid 11) := box17503_14_gram1548_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run16_eq : (box17503_14_gram1548_run8.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130)) = box17503_14_gram1548_run16 := by decide +kernel

private def box17503_14_gram1548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run16.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210))).map Grid.toRows)
private def box17503_14_gram1548_run24 : Option (Grid 11) := box17503_14_gram1548_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run24_eq : (box17503_14_gram1548_run16.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210)) = box17503_14_gram1548_run24 := by decide +kernel

private def box17503_14_gram1548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run24.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a9729682959052))).map Grid.toRows)
private def box17503_14_gram1548_run32 : Option (Grid 11) := box17503_14_gram1548_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run32_eq : (box17503_14_gram1548_run24.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a9729682959052)) = box17503_14_gram1548_run32 := by decide +kernel

private def box17503_14_gram1548_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run32.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941))).map Grid.toRows)
private def box17503_14_gram1548_run40 : Option (Grid 11) := box17503_14_gram1548_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run40_eq : (box17503_14_gram1548_run32.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941)) = box17503_14_gram1548_run40 := by decide +kernel

private def box17503_14_gram1548_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run40.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a9))).map Grid.toRows)
private def box17503_14_gram1548_run48 : Option (Grid 11) := box17503_14_gram1548_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run48_eq : (box17503_14_gram1548_run40.bind (run row17503Orientation.signs 8 0x312032a821a48294429342a1a2513251823184902130321082a9)) = box17503_14_gram1548_run48 := by decide +kernel

private def box17503_14_gram1548_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1548_run48.bind (run row17503Orientation.signs 5 0x312032a821a482944293))).map Grid.toRows)
private def box17503_14_gram1548_run56 : Option (Grid 11) := box17503_14_gram1548_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1548_run56_eq : (box17503_14_gram1548_run48.bind (run row17503Orientation.signs 5 0x312032a821a482944293)) = box17503_14_gram1548_run56 := by decide +kernel

private theorem box17503_14_gram1548_run : box17503_14_gram1547_left.bind (run row17503Orientation.signs 61 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a053a891a851a840a1a381a081a25121a0) = box17503_14_gram1548_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a053a891a851a840a1a381a081a25121a0 box17503_14_gram1548_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a0 box17503_14_gram1548_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130 box17503_14_gram1548_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210 box17503_14_gram1548_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a9729682959052 box17503_14_gram1548_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941 box17503_14_gram1548_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a821a48294429342a1a2513251823184902130321082a9 box17503_14_gram1548_run48_eq (box17503_14_gram1548_run56_eq)))))))

def box17503_14_gram1548 : Tree 11 := .close 61 0x312032a821a48294429342a1a2513251823184902130321082a993a84276a285905292a1a2513251a941502191802130321064a972968295905292a1a251725142513251502121303210325121303210a9435043435132512130321095a893a854a190813251a94121a053a891a851a840a1a381a081a25121a0
private theorem box17503_14_gram1548_checked : box17503_14_gram1548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1547_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1548_run (by decide +kernel)

private def box17503_14_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1547_right.bind (run row17503Orientation.signs 8 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a94191a851a850a884a140a1a381a08121a0))).map Grid.toRows)
private def box17503_14_gram1549_run0 : Option (Grid 11) := box17503_14_gram1549_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1549_run0_eq : (box17503_14_gram1547_right.bind (run row17503Orientation.signs 8 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a94191a851a850a884a140a1a381a08121a0)) = box17503_14_gram1549_run0 := by decide +kernel

private def box17503_14_gram1549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1549_run0.bind (run row17503Orientation.signs 8 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a941))).map Grid.toRows)
private def box17503_14_gram1549_run8 : Option (Grid 11) := box17503_14_gram1549_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1549_run8_eq : (box17503_14_gram1549_run0.bind (run row17503Orientation.signs 8 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a941)) = box17503_14_gram1549_run8 := by decide +kernel

private def box17503_14_gram1549_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1549_run8.bind (run row17503Orientation.signs 8 0x905292a195a893a8a943a251502121a093a8a943))).map Grid.toRows)
private def box17503_14_gram1549_run16 : Option (Grid 11) := box17503_14_gram1549_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1549_run16_eq : (box17503_14_gram1549_run8.bind (run row17503Orientation.signs 8 0x905292a195a893a8a943a251502121a093a8a943)) = box17503_14_gram1549_run16 := by decide +kernel

private def box17503_14_gram1549_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1549_run16.bind (run row17503Orientation.signs 2 0x905292a1))).map Grid.toRows)
private def box17503_14_gram1549_run24 : Option (Grid 11) := box17503_14_gram1549_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1549_run24_eq : (box17503_14_gram1549_run16.bind (run row17503Orientation.signs 2 0x905292a1)) = box17503_14_gram1549_run24 := by decide +kernel

private theorem box17503_14_gram1549_run : box17503_14_gram1547_right.bind (run row17503Orientation.signs 26 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a94191a851a850a884a140a1a381a08121a0) = box17503_14_gram1549_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a94191a851a850a884a140a1a381a08121a0 box17503_14_gram1549_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a941 box17503_14_gram1549_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x905292a195a893a8a943a251502121a093a8a943 box17503_14_gram1549_run16_eq (box17503_14_gram1549_run24_eq)))

private def box17503_14_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1549_run24 0 0 1 8 (182698065279661) false).map Grid.toRows)
private def box17503_14_gram1549_left : Option (Grid 11) := box17503_14_gram1549_leftRows.map Grid.ofRows
private theorem box17503_14_gram1549_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1549_run24 0 0 1 8 (182698065279661) false = box17503_14_gram1549_left := by decide +kernel

private def box17503_14_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1549_run24 0 0 1 8 (182698065279661) true).map Grid.toRows)
private def box17503_14_gram1549_right : Option (Grid 11) := box17503_14_gram1549_rightRows.map Grid.ofRows
private theorem box17503_14_gram1549_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1549_run24 0 0 1 8 (182698065279661) true = box17503_14_gram1549_right := by decide +kernel

private def box17503_14_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1549_left.bind (run row17503Orientation.signs 8 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180))).map Grid.toRows)
private def box17503_14_gram1550_run0 : Option (Grid 11) := box17503_14_gram1550_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1550_run0_eq : (box17503_14_gram1549_left.bind (run row17503Orientation.signs 8 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180)) = box17503_14_gram1550_run0 := by decide +kernel

private def box17503_14_gram1550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1550_run0.bind (run row17503Orientation.signs 8 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a381))).map Grid.toRows)
private def box17503_14_gram1550_run8 : Option (Grid 11) := box17503_14_gram1550_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1550_run8_eq : (box17503_14_gram1550_run0.bind (run row17503Orientation.signs 8 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a381)) = box17503_14_gram1550_run8 := by decide +kernel

private def box17503_14_gram1550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1550_run8.bind (run row17503Orientation.signs 8 0x932132909180923021309320321032a921a993a892769184))).map Grid.toRows)
private def box17503_14_gram1550_run16 : Option (Grid 11) := box17503_14_gram1550_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1550_run16_eq : (box17503_14_gram1550_run8.bind (run row17503Orientation.signs 8 0x932132909180923021309320321032a921a993a892769184)) = box17503_14_gram1550_run16 := by decide +kernel

private def box17503_14_gram1550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1550_run16.bind (run row17503Orientation.signs 4 0x9321329091809230))).map Grid.toRows)
private def box17503_14_gram1550_run24 : Option (Grid 11) := box17503_14_gram1550_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1550_run24_eq : (box17503_14_gram1550_run16.bind (run row17503Orientation.signs 4 0x9321329091809230)) = box17503_14_gram1550_run24 := by decide +kernel

private theorem box17503_14_gram1550_run : box17503_14_gram1549_left.bind (run row17503Orientation.signs 28 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180) = box17503_14_gram1550_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180 box17503_14_gram1550_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a381 box17503_14_gram1550_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x932132909180923021309320321032a921a993a892769184 box17503_14_gram1550_run16_eq (box17503_14_gram1550_run24_eq)))

def box17503_14_gram1550 : Tree 11 := .close 28 0x932132909180923021309320321032a921a993a892769184908497a3a943905284a192a140a1a3814381a081a25172518031502121a09180
private theorem box17503_14_gram1550_checked : box17503_14_gram1550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1549_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1550_run (by decide +kernel)

private def box17503_14_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1549_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a993a851a89184a94384a1a3814381))).map Grid.toRows)
private def box17503_14_gram1551_run0 : Option (Grid 11) := box17503_14_gram1551_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1551_run0_eq : (box17503_14_gram1549_right.bind (run row17503Orientation.signs 8 0x80944093905292a1a25150212130321032a993a851a89184a94384a1a3814381)) = box17503_14_gram1551_run0 := by decide +kernel

private def box17503_14_gram1551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1551_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121303210))).map Grid.toRows)
private def box17503_14_gram1551_run8 : Option (Grid 11) := box17503_14_gram1551_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1551_run8_eq : (box17503_14_gram1551_run0.bind (run row17503Orientation.signs 8 0x80944093905292a1a251502121303210)) = box17503_14_gram1551_run8 := by decide +kernel

private theorem box17503_14_gram1551_run : box17503_14_gram1549_right.bind (run row17503Orientation.signs 16 0x80944093905292a1a25150212130321032a993a851a89184a94384a1a3814381) = box17503_14_gram1551_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x80944093905292a1a25150212130321032a993a851a89184a94384a1a3814381 box17503_14_gram1551_run0_eq (box17503_14_gram1551_run8_eq)

def box17503_14_gram1551 : Tree 11 := .close 16 0x80944093905292a1a25150212130321032a993a851a89184a94384a1a3814381
private theorem box17503_14_gram1551_checked : box17503_14_gram1551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1549_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1551_run (by decide +kernel)

def box17503_14_gram1549 : Tree 11 := .split 26 0x905292a195a893a8a943a251502121a093a8a9439043a25121a093a875a14381a251a94191a851a850a884a140a1a381a08121a0 1 8 (182698065279661) box17503_14_gram1550 box17503_14_gram1551
private theorem box17503_14_gram1549_checked : box17503_14_gram1549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1547_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1549_run box17503_14_gram1549_left_eq box17503_14_gram1549_right_eq box17503_14_gram1550_checked box17503_14_gram1551_checked

def box17503_14_gram1547 : Tree 11 := .split 13 0xa25121a0a25121a0a25151a891a4908484a174a140a1a081a031 8 10 (-83546809029229) box17503_14_gram1548 box17503_14_gram1549
private theorem box17503_14_gram1547_checked : box17503_14_gram1547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1541_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1547_run box17503_14_gram1547_left_eq box17503_14_gram1547_right_eq box17503_14_gram1548_checked box17503_14_gram1549_checked

def box17503_14_gram1541 : Tree 11 := .split 11 0x7451954375a154a14381903153a851a884a1a3818031 1 10 (120531725100087) box17503_14_gram1542 box17503_14_gram1547
private theorem box17503_14_gram1541_checked : box17503_14_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1540_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1541_run box17503_14_gram1541_left_eq box17503_14_gram1541_right_eq box17503_14_gram1542_checked box17503_14_gram1547_checked

private def box17503_14_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1540_right.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381438184318031))).map Grid.toRows)
private def box17503_14_gram1552_run0 : Option (Grid 11) := box17503_14_gram1552_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1552_run0_eq : (box17503_14_gram1540_right.bind (run row17503Orientation.signs 8 0x954354a1903153a851a8a381438184318031)) = box17503_14_gram1552_run0 := by decide +kernel

private def box17503_14_gram1552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1552_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_14_gram1552_run8 : Option (Grid 11) := box17503_14_gram1552_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1552_run8_eq : (box17503_14_gram1552_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_14_gram1552_run8 := by decide +kernel

private theorem box17503_14_gram1552_run : box17503_14_gram1540_right.bind (run row17503Orientation.signs 9 0x954354a1903153a851a8a381438184318031) = box17503_14_gram1552_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x954354a1903153a851a8a381438184318031 box17503_14_gram1552_run0_eq (box17503_14_gram1552_run8_eq)

private def box17503_14_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1552_run8 0 0 1 10 (120531725100087) false).map Grid.toRows)
private def box17503_14_gram1552_left : Option (Grid 11) := box17503_14_gram1552_leftRows.map Grid.ofRows
private theorem box17503_14_gram1552_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1552_run8 0 0 1 10 (120531725100087) false = box17503_14_gram1552_left := by decide +kernel

private def box17503_14_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1552_run8 0 0 1 10 (120531725100087) true).map Grid.toRows)
private def box17503_14_gram1552_right : Option (Grid 11) := box17503_14_gram1552_rightRows.map Grid.ofRows
private theorem box17503_14_gram1552_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1552_run8 0 0 1 10 (120531725100087) true = box17503_14_gram1552_right := by decide +kernel

private def box17503_14_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1552_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1))).map Grid.toRows)
private def box17503_14_gram1553_run0 : Option (Grid 11) := box17503_14_gram1553_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1553_run0_eq : (box17503_14_gram1552_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1)) = box17503_14_gram1553_run0 := by decide +kernel

private theorem box17503_14_gram1553_run : box17503_14_gram1552_left.bind (run row17503Orientation.signs 4 0xa0414031438184a1) = box17503_14_gram1553_run0 :=
  box17503_14_gram1553_run0_eq

private def box17503_14_gram1553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1553_run0 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1553_left : Option (Grid 11) := box17503_14_gram1553_leftRows.map Grid.ofRows
private theorem box17503_14_gram1553_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1553_run0 0 0 8 10 (-83546809029229) false = box17503_14_gram1553_left := by decide +kernel

private def box17503_14_gram1553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1553_run0 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1553_right : Option (Grid 11) := box17503_14_gram1553_rightRows.map Grid.ofRows
private theorem box17503_14_gram1553_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1553_run0 0 0 8 10 (-83546809029229) true = box17503_14_gram1553_right := by decide +kernel

private def box17503_14_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1553_left.bind (run row17503Orientation.signs 8 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a1a381a081))).map Grid.toRows)
private def box17503_14_gram1554_run0 : Option (Grid 11) := box17503_14_gram1554_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1554_run0_eq : (box17503_14_gram1553_left.bind (run row17503Orientation.signs 8 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a1a381a081)) = box17503_14_gram1554_run0 := by decide +kernel

private def box17503_14_gram1554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1554_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351))).map Grid.toRows)
private def box17503_14_gram1554_run8 : Option (Grid 11) := box17503_14_gram1554_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1554_run8_eq : (box17503_14_gram1554_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351)) = box17503_14_gram1554_run8 := by decide +kernel

private def box17503_14_gram1554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1554_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285829592a1a25121a0a251a041403121a04351))).map Grid.toRows)
private def box17503_14_gram1554_run16 : Option (Grid 11) := box17503_14_gram1554_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1554_run16_eq : (box17503_14_gram1554_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285829592a1a25121a0a251a041403121a04351)) = box17503_14_gram1554_run16 := by decide +kernel

private def box17503_14_gram1554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1554_run16.bind (run row17503Orientation.signs 4 0xa25121a0a2858295))).map Grid.toRows)
private def box17503_14_gram1554_run24 : Option (Grid 11) := box17503_14_gram1554_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1554_run24_eq : (box17503_14_gram1554_run16.bind (run row17503Orientation.signs 4 0xa25121a0a2858295)) = box17503_14_gram1554_run24 := by decide +kernel

private theorem box17503_14_gram1554_run : box17503_14_gram1553_left.bind (run row17503Orientation.signs 28 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a1a381a081) = box17503_14_gram1554_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a1a381a081 box17503_14_gram1554_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351 box17503_14_gram1554_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a285829592a1a25121a0a251a041403121a04351 box17503_14_gram1554_run16_eq (box17503_14_gram1554_run24_eq)))

private def box17503_14_gram1554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1554_run24 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1554_left : Option (Grid 11) := box17503_14_gram1554_leftRows.map Grid.ofRows
private theorem box17503_14_gram1554_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1554_run24 0 0 1 8 (194676495040075) false = box17503_14_gram1554_left := by decide +kernel

private def box17503_14_gram1554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1554_run24 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1554_right : Option (Grid 11) := box17503_14_gram1554_rightRows.map Grid.ofRows
private theorem box17503_14_gram1554_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1554_run24 0 0 1 8 (194676495040075) true = box17503_14_gram1554_right := by decide +kernel

private def box17503_14_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1554_left.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3a943a38193814381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1555_run0 : Option (Grid 11) := box17503_14_gram1555_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1555_run0_eq : (box17503_14_gram1554_left.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3a943a38193814381a081a251803121a0)) = box17503_14_gram1555_run0 := by decide +kernel

private def box17503_14_gram1555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1555_run0.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3))).map Grid.toRows)
private def box17503_14_gram1555_run8 : Option (Grid 11) := box17503_14_gram1555_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1555_run8_eq : (box17503_14_gram1555_run0.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3)) = box17503_14_gram1555_run8 := by decide +kernel

private def box17503_14_gram1555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1555_run8.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351))).map Grid.toRows)
private def box17503_14_gram1555_run16 : Option (Grid 11) := box17503_14_gram1555_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1555_run16_eq : (box17503_14_gram1555_run8.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351)) = box17503_14_gram1555_run16 := by decide +kernel

private def box17503_14_gram1555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1555_run16.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a9))).map Grid.toRows)
private def box17503_14_gram1555_run24 : Option (Grid 11) := box17503_14_gram1555_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1555_run24_eq : (box17503_14_gram1555_run16.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a9)) = box17503_14_gram1555_run24 := by decide +kernel

private def box17503_14_gram1555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1555_run24.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251))).map Grid.toRows)
private def box17503_14_gram1555_run32 : Option (Grid 11) := box17503_14_gram1555_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1555_run32_eq : (box17503_14_gram1555_run24.bind (run row17503Orientation.signs 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251)) = box17503_14_gram1555_run32 := by decide +kernel

private def box17503_14_gram1555_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1555_run32.bind (run row17503Orientation.signs 8 0x21949164216461546493429364536372))).map Grid.toRows)
private def box17503_14_gram1555_run40 : Option (Grid 11) := box17503_14_gram1555_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1555_run40_eq : (box17503_14_gram1555_run32.bind (run row17503Orientation.signs 8 0x21949164216461546493429364536372)) = box17503_14_gram1555_run40 := by decide +kernel

private theorem box17503_14_gram1555_run : box17503_14_gram1554_left.bind (run row17503Orientation.signs 48 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3a943a38193814381a081a251803121a0) = box17503_14_gram1555_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3a943a38193814381a081a251803121a0 box17503_14_gram1555_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3 box17503_14_gram1555_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351 box17503_14_gram1555_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a9 box17503_14_gram1555_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x219491642164615464934293645363726172615292a142a16571a2717261a251 box17503_14_gram1555_run32_eq (box17503_14_gram1555_run40_eq)))))

def box17503_14_gram1555 : Tree 11 := .close 48 0x219491642164615464934293645363726172615292a142a16571a2717261a251725142513251652121306120321032a993a861947183a943605275a154a14351a25121a064a993a853a851a850a887a3a943a38193814381a081a251803121a0
private theorem box17503_14_gram1555_checked : box17503_14_gram1555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1554_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1555_run (by decide +kernel)

private def box17503_14_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1554_right.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a21064a991a861a851a8a943a3819381a081))).map Grid.toRows)
private def box17503_14_gram1556_run0 : Option (Grid 11) := box17503_14_gram1556_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1556_run0_eq : (box17503_14_gram1554_right.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a21064a991a861a851a8a943a3819381a081)) = box17503_14_gram1556_run0 := by decide +kernel

private def box17503_14_gram1556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1556_run0.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a210))).map Grid.toRows)
private def box17503_14_gram1556_run8 : Option (Grid 11) := box17503_14_gram1556_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1556_run8_eq : (box17503_14_gram1556_run0.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a210)) = box17503_14_gram1556_run8 := by decide +kernel

private def box17503_14_gram1556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1556_run8.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a2517251823165212130321032a851984296))).map Grid.toRows)
private def box17503_14_gram1556_run16 : Option (Grid 11) := box17503_14_gram1556_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1556_run16_eq : (box17503_14_gram1556_run8.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a2517251823165212130321032a851984296)) = box17503_14_gram1556_run16 := by decide +kernel

private def box17503_14_gram1556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1556_run16.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a251))).map Grid.toRows)
private def box17503_14_gram1556_run24 : Option (Grid 11) := box17503_14_gram1556_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1556_run24_eq : (box17503_14_gram1556_run16.bind (run row17503Orientation.signs 8 0x321032a82176619464926482865292a142a1a251)) = box17503_14_gram1556_run24 := by decide +kernel

private def box17503_14_gram1556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1556_run24.bind (run row17503Orientation.signs 2 0x321032a8))).map Grid.toRows)
private def box17503_14_gram1556_run32 : Option (Grid 11) := box17503_14_gram1556_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1556_run32_eq : (box17503_14_gram1556_run24.bind (run row17503Orientation.signs 2 0x321032a8)) = box17503_14_gram1556_run32 := by decide +kernel

private theorem box17503_14_gram1556_run : box17503_14_gram1554_right.bind (run row17503Orientation.signs 34 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a21064a991a861a851a8a943a3819381a081) = box17503_14_gram1556_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a21064a991a861a851a8a943a3819381a081 box17503_14_gram1556_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a210 box17503_14_gram1556_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a82176619464926482865292a142a1a2517251823165212130321032a851984296 box17503_14_gram1556_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a82176619464926482865292a142a1a251 box17503_14_gram1556_run24_eq (box17503_14_gram1556_run32_eq))))

def box17503_14_gram1556 : Tree 11 := .close 34 0x321032a82176619464926482865292a142a1a2517251823165212130321032a85198429682a5619475a192a1a251425121a0a21064a991a861a851a8a943a3819381a081
private theorem box17503_14_gram1556_checked : box17503_14_gram1556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1554_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1556_run (by decide +kernel)

def box17503_14_gram1554 : Tree 11 := .split 28 0xa25121a0a285829592a1a25121a0a251a041403121a04351a251a0414031215095a8504354a14351a94153a891a851a887a184a1a381a081 1 8 (194676495040075) box17503_14_gram1555 box17503_14_gram1556
private theorem box17503_14_gram1554_checked : box17503_14_gram1554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1553_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1554_run box17503_14_gram1554_left_eq box17503_14_gram1554_right_eq box17503_14_gram1555_checked box17503_14_gram1556_checked

private def box17503_14_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1553_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a251a94191a851a884a1a381a081))).map Grid.toRows)
private def box17503_14_gram1557_run0 : Option (Grid 11) := box17503_14_gram1557_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1557_run0_eq : (box17503_14_gram1553_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a093a8a251a94191a851a884a1a381a081)) = box17503_14_gram1557_run0 := by decide +kernel

private def box17503_14_gram1557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1557_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_14_gram1557_run8 : Option (Grid 11) := box17503_14_gram1557_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1557_run8_eq : (box17503_14_gram1557_run0.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_14_gram1557_run8 := by decide +kernel

private theorem box17503_14_gram1557_run : box17503_14_gram1553_right.bind (run row17503Orientation.signs 12 0xa25121a0a25121a093a8a251a94191a851a884a1a381a081) = box17503_14_gram1557_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a093a8a251a94191a851a884a1a381a081 box17503_14_gram1557_run0_eq (box17503_14_gram1557_run8_eq)

private def box17503_14_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1557_run8 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1557_left : Option (Grid 11) := box17503_14_gram1557_leftRows.map Grid.ofRows
private theorem box17503_14_gram1557_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1557_run8 0 0 1 8 (194676495040075) false = box17503_14_gram1557_left := by decide +kernel

private def box17503_14_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1557_run8 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1557_right : Option (Grid 11) := box17503_14_gram1557_rightRows.map Grid.ofRows
private theorem box17503_14_gram1557_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1557_run8 0 0 1 8 (194676495040075) true = box17503_14_gram1557_right := by decide +kernel

private def box17503_14_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1557_left.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a8918487a3a94384a1a3814381a081803121a0))).map Grid.toRows)
private def box17503_14_gram1558_run0 : Option (Grid 11) := box17503_14_gram1558_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1558_run0_eq : (box17503_14_gram1557_left.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a8918487a3a94384a1a3814381a081803121a0)) = box17503_14_gram1558_run0 := by decide +kernel

private def box17503_14_gram1558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1558_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a89184))).map Grid.toRows)
private def box17503_14_gram1558_run8 : Option (Grid 11) := box17503_14_gram1558_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1558_run8_eq : (box17503_14_gram1558_run0.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a89184)) = box17503_14_gram1558_run8 := by decide +kernel

private def box17503_14_gram1558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1558_run8.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a251725142513251))).map Grid.toRows)
private def box17503_14_gram1558_run16 : Option (Grid 11) := box17503_14_gram1558_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1558_run16_eq : (box17503_14_gram1558_run8.bind (run row17503Orientation.signs 8 0x32a7729692763254429354a192a14381a251725142513251)) = box17503_14_gram1558_run16 := by decide +kernel

private def box17503_14_gram1558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1558_run16.bind (run row17503Orientation.signs 4 0x32a7729692763254))).map Grid.toRows)
private def box17503_14_gram1558_run24 : Option (Grid 11) := box17503_14_gram1558_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1558_run24_eq : (box17503_14_gram1558_run16.bind (run row17503Orientation.signs 4 0x32a7729692763254)) = box17503_14_gram1558_run24 := by decide +kernel

private theorem box17503_14_gram1558_run : box17503_14_gram1557_left.bind (run row17503Orientation.signs 28 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a8918487a3a94384a1a3814381a081803121a0) = box17503_14_gram1558_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a8918487a3a94384a1a3814381a081803121a0 box17503_14_gram1558_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a89184 box17503_14_gram1558_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x32a7729692763254429354a192a14381a251725142513251 box17503_14_gram1558_run16_eq (box17503_14_gram1558_run24_eq)))

def box17503_14_gram1558 : Tree 11 := .close 28 0x32a7729692763254429354a192a14381a25172514251325121a0321097a875a893a853a851a8918487a3a94384a1a3814381a081803121a0
private theorem box17503_14_gram1558_checked : box17503_14_gram1558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1557_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1558_run (by decide +kernel)

private def box17503_14_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1557_right.bind (run row17503Orientation.signs 8 0x321021a432944293924342a1a25142512130321093a8a943325121a0a21053a8a3814381a0818031))).map Grid.toRows)
private def box17503_14_gram1559_run0 : Option (Grid 11) := box17503_14_gram1559_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1559_run0_eq : (box17503_14_gram1557_right.bind (run row17503Orientation.signs 8 0x321021a432944293924342a1a25142512130321093a8a943325121a0a21053a8a3814381a0818031)) = box17503_14_gram1559_run0 := by decide +kernel

private def box17503_14_gram1559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1559_run0.bind (run row17503Orientation.signs 8 0x321021a432944293924342a1a25142512130321093a8a943))).map Grid.toRows)
private def box17503_14_gram1559_run8 : Option (Grid 11) := box17503_14_gram1559_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1559_run8_eq : (box17503_14_gram1559_run0.bind (run row17503Orientation.signs 8 0x321021a432944293924342a1a25142512130321093a8a943)) = box17503_14_gram1559_run8 := by decide +kernel

private def box17503_14_gram1559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1559_run8.bind (run row17503Orientation.signs 4 0x321021a432944293))).map Grid.toRows)
private def box17503_14_gram1559_run16 : Option (Grid 11) := box17503_14_gram1559_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1559_run16_eq : (box17503_14_gram1559_run8.bind (run row17503Orientation.signs 4 0x321021a432944293)) = box17503_14_gram1559_run16 := by decide +kernel

private theorem box17503_14_gram1559_run : box17503_14_gram1557_right.bind (run row17503Orientation.signs 20 0x321021a432944293924342a1a25142512130321093a8a943325121a0a21053a8a3814381a0818031) = box17503_14_gram1559_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x321021a432944293924342a1a25142512130321093a8a943325121a0a21053a8a3814381a0818031 box17503_14_gram1559_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x321021a432944293924342a1a25142512130321093a8a943 box17503_14_gram1559_run8_eq (box17503_14_gram1559_run16_eq))

def box17503_14_gram1559 : Tree 11 := .close 20 0x321021a432944293924342a1a25142512130321093a8a943325121a0a21053a8a3814381a0818031
private theorem box17503_14_gram1559_checked : box17503_14_gram1559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1557_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1559_run (by decide +kernel)

def box17503_14_gram1557 : Tree 11 := .split 12 0xa25121a0a25121a093a8a251a94191a851a884a1a381a081 1 8 (194676495040075) box17503_14_gram1558 box17503_14_gram1559
private theorem box17503_14_gram1557_checked : box17503_14_gram1557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1553_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1557_run box17503_14_gram1557_left_eq box17503_14_gram1557_right_eq box17503_14_gram1558_checked box17503_14_gram1559_checked

def box17503_14_gram1553 : Tree 11 := .split 4 0xa0414031438184a1 8 10 (-83546809029229) box17503_14_gram1554 box17503_14_gram1557
private theorem box17503_14_gram1553_checked : box17503_14_gram1553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1552_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1553_run box17503_14_gram1553_left_eq box17503_14_gram1553_right_eq box17503_14_gram1554_checked box17503_14_gram1557_checked

private def box17503_14_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1552_right.bind (run row17503Orientation.signs 8 0xa25121505043a041403154a14351a94153a891a851a891a451a487a154a1a381a081))).map Grid.toRows)
private def box17503_14_gram1560_run0 : Option (Grid 11) := box17503_14_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1560_run0_eq : (box17503_14_gram1552_right.bind (run row17503Orientation.signs 8 0xa25121505043a041403154a14351a94153a891a851a891a451a487a154a1a381a081)) = box17503_14_gram1560_run0 := by decide +kernel

private def box17503_14_gram1560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1560_run0.bind (run row17503Orientation.signs 8 0xa25121505043a041403154a14351a94153a8))).map Grid.toRows)
private def box17503_14_gram1560_run8 : Option (Grid 11) := box17503_14_gram1560_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1560_run8_eq : (box17503_14_gram1560_run0.bind (run row17503Orientation.signs 8 0xa25121505043a041403154a14351a94153a8)) = box17503_14_gram1560_run8 := by decide +kernel

private def box17503_14_gram1560_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1560_run8.bind (run row17503Orientation.signs 1 0xa251))).map Grid.toRows)
private def box17503_14_gram1560_run16 : Option (Grid 11) := box17503_14_gram1560_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1560_run16_eq : (box17503_14_gram1560_run8.bind (run row17503Orientation.signs 1 0xa251)) = box17503_14_gram1560_run16 := by decide +kernel

private theorem box17503_14_gram1560_run : box17503_14_gram1552_right.bind (run row17503Orientation.signs 17 0xa25121505043a041403154a14351a94153a891a851a891a451a487a154a1a381a081) = box17503_14_gram1560_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa25121505043a041403154a14351a94153a891a851a891a451a487a154a1a381a081 box17503_14_gram1560_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa25121505043a041403154a14351a94153a8 box17503_14_gram1560_run8_eq (box17503_14_gram1560_run16_eq))

private def box17503_14_gram1560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1560_run16 0 0 8 10 (-83546809029229) false).map Grid.toRows)
private def box17503_14_gram1560_left : Option (Grid 11) := box17503_14_gram1560_leftRows.map Grid.ofRows
private theorem box17503_14_gram1560_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1560_run16 0 0 8 10 (-83546809029229) false = box17503_14_gram1560_left := by decide +kernel

private def box17503_14_gram1560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1560_run16 0 0 8 10 (-83546809029229) true).map Grid.toRows)
private def box17503_14_gram1560_right : Option (Grid 11) := box17503_14_gram1560_rightRows.map Grid.ofRows
private theorem box17503_14_gram1560_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1560_run16 0 0 8 10 (-83546809029229) true = box17503_14_gram1560_right := by decide +kernel

private def box17503_14_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1560_left.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a853a891a861a851a886a784a1a381a081))).map Grid.toRows)
private def box17503_14_gram1561_run0 : Option (Grid 11) := box17503_14_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run0_eq : (box17503_14_gram1560_left.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a853a891a861a851a886a784a1a381a081)) = box17503_14_gram1561_run0 := by decide +kernel

private def box17503_14_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run0.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a8))).map Grid.toRows)
private def box17503_14_gram1561_run8 : Option (Grid 11) := box17503_14_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run8_eq : (box17503_14_gram1561_run0.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a8)) = box17503_14_gram1561_run8 := by decide +kernel

private def box17503_14_gram1561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run8.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a1))).map Grid.toRows)
private def box17503_14_gram1561_run16 : Option (Grid 11) := box17503_14_gram1561_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run16_eq : (box17503_14_gram1561_run8.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a1)) = box17503_14_gram1561_run16 := by decide +kernel

private def box17503_14_gram1561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run16.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a251))).map Grid.toRows)
private def box17503_14_gram1561_run24 : Option (Grid 11) := box17503_14_gram1561_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run24_eq : (box17503_14_gram1561_run16.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a251)) = box17503_14_gram1561_run24 := by decide +kernel

private def box17503_14_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run24.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8))).map Grid.toRows)
private def box17503_14_gram1561_run32 : Option (Grid 11) := box17503_14_gram1561_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run32_eq : (box17503_14_gram1561_run24.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8)) = box17503_14_gram1561_run32 := by decide +kernel

private def box17503_14_gram1561_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run32.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a58695619490526052))).map Grid.toRows)
private def box17503_14_gram1561_run40 : Option (Grid 11) := box17503_14_gram1561_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run40_eq : (box17503_14_gram1561_run32.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a58695619490526052)) = box17503_14_gram1561_run40 := by decide +kernel

private def box17503_14_gram1561_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run40.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120))).map Grid.toRows)
private def box17503_14_gram1561_run48 : Option (Grid 11) := box17503_14_gram1561_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run48_eq : (box17503_14_gram1561_run40.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120)) = box17503_14_gram1561_run48 := by decide +kernel

private def box17503_14_gram1561_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run48.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a271))).map Grid.toRows)
private def box17503_14_gram1561_run56 : Option (Grid 11) := box17503_14_gram1561_run56Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run56_eq : (box17503_14_gram1561_run48.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a271)) = box17503_14_gram1561_run56 := by decide +kernel

private def box17503_14_gram1561_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1561_run56.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a2))).map Grid.toRows)
private def box17503_14_gram1561_run64 : Option (Grid 11) := box17503_14_gram1561_run64Rows.map Grid.ofRows
private theorem box17503_14_gram1561_run64_eq : (box17503_14_gram1561_run56.bind (run row17503Orientation.signs 8 0x61a7a697a6856194865454a3a94397a2)) = box17503_14_gram1561_run64 := by decide +kernel

private theorem box17503_14_gram1561_run : box17503_14_gram1560_left.bind (run row17503Orientation.signs 72 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a853a891a861a851a886a784a1a381a081) = box17503_14_gram1561_run64 :=
  run_from_eq row17503Orientation.signs 8 64 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a853a891a861a851a886a784a1a381a081 box17503_14_gram1561_run0_eq (run_from_eq row17503Orientation.signs 8 56 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a8 box17503_14_gram1561_run8_eq (run_from_eq row17503Orientation.signs 8 48 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a1 box17503_14_gram1561_run16_eq (run_from_eq row17503Orientation.signs 8 40 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a251 box17503_14_gram1561_run24_eq (run_from_eq row17503Orientation.signs 8 32 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8 box17503_14_gram1561_run32_eq (run_from_eq row17503Orientation.signs 8 24 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a58695619490526052 box17503_14_gram1561_run40_eq (run_from_eq row17503Orientation.signs 8 16 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120 box17503_14_gram1561_run48_eq (run_from_eq row17503Orientation.signs 8 8 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a271 box17503_14_gram1561_run56_eq (box17503_14_gram1561_run64_eq))))))))

def box17503_14_gram1561 : Tree 11 := .close 72 0x61a7a697a6856194865454a3a94397a264926482a3729172976292a142a1a2717261a251725132516521869021306120321032a8429682a5869561949052605292a16451a251652150212130321032a8659882a58295619492a165714351a2512130321064a995a8329575a154a192a193819081a251a941503121a0a21095a853a891a861a851a886a784a1a381a081
private theorem box17503_14_gram1561_checked : box17503_14_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1560_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1561_run (by decide +kernel)

private def box17503_14_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1560_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a9415031215095a893a853a891a851a850a886a7a381))).map Grid.toRows)
private def box17503_14_gram1562_run0 : Option (Grid 11) := box17503_14_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1562_run0_eq : (box17503_14_gram1560_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a9415031215095a893a853a891a851a850a886a7a381)) = box17503_14_gram1562_run0 := by decide +kernel

private def box17503_14_gram1562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1562_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a94150312150))).map Grid.toRows)
private def box17503_14_gram1562_run8 : Option (Grid 11) := box17503_14_gram1562_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1562_run8_eq : (box17503_14_gram1562_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a94150312150)) = box17503_14_gram1562_run8 := by decide +kernel

private def box17503_14_gram1562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1562_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8))).map Grid.toRows)
private def box17503_14_gram1562_run16 : Option (Grid 11) := box17503_14_gram1562_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1562_run16_eq : (box17503_14_gram1562_run8.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8)) = box17503_14_gram1562_run16 := by decide +kernel

private def box17503_14_gram1562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1562_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a0))).map Grid.toRows)
private def box17503_14_gram1562_run24 : Option (Grid 11) := box17503_14_gram1562_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1562_run24_eq : (box17503_14_gram1562_run16.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a285829592a1a251a041403121a0)) = box17503_14_gram1562_run24 := by decide +kernel

private def box17503_14_gram1562_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1562_run24.bind (run row17503Orientation.signs 3 0xa25121a0a251))).map Grid.toRows)
private def box17503_14_gram1562_run32 : Option (Grid 11) := box17503_14_gram1562_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1562_run32_eq : (box17503_14_gram1562_run24.bind (run row17503Orientation.signs 3 0xa25121a0a251)) = box17503_14_gram1562_run32 := by decide +kernel

private theorem box17503_14_gram1562_run : box17503_14_gram1560_right.bind (run row17503Orientation.signs 35 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a9415031215095a893a853a891a851a850a886a7a381) = box17503_14_gram1562_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a9415031215095a893a853a891a851a850a886a7a381 box17503_14_gram1562_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a94150312150 box17503_14_gram1562_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8 box17503_14_gram1562_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa25121a0a25121a0a285829592a1a251a041403121a0 box17503_14_gram1562_run24_eq (box17503_14_gram1562_run32_eq))))

private def box17503_14_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1562_run32 0 0 1 8 (194676495040075) false).map Grid.toRows)
private def box17503_14_gram1562_left : Option (Grid 11) := box17503_14_gram1562_leftRows.map Grid.ofRows
private theorem box17503_14_gram1562_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1562_run32 0 0 1 8 (194676495040075) false = box17503_14_gram1562_left := by decide +kernel

private def box17503_14_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1562_run32 0 0 1 8 (194676495040075) true).map Grid.toRows)
private def box17503_14_gram1562_right : Option (Grid 11) := box17503_14_gram1562_rightRows.map Grid.ofRows
private theorem box17503_14_gram1562_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1562_run32 0 0 1 8 (194676495040075) true = box17503_14_gram1562_right := by decide +kernel

private def box17503_14_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1562_left.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3a94392a140a1a381a081a251803121a0))).map Grid.toRows)
private def box17503_14_gram1563_run0 : Option (Grid 11) := box17503_14_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run0_eq : (box17503_14_gram1562_left.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3a94392a140a1a381a081a251803121a0)) = box17503_14_gram1563_run0 := by decide +kernel

private def box17503_14_gram1563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1563_run0.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3))).map Grid.toRows)
private def box17503_14_gram1563_run8 : Option (Grid 11) := box17503_14_gram1563_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run8_eq : (box17503_14_gram1563_run0.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3)) = box17503_14_gram1563_run8 := by decide +kernel

private def box17503_14_gram1563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1563_run8.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a251502121303210))).map Grid.toRows)
private def box17503_14_gram1563_run16 : Option (Grid 11) := box17503_14_gram1563_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run16_eq : (box17503_14_gram1563_run8.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a251502121303210)) = box17503_14_gram1563_run16 := by decide +kernel

private def box17503_14_gram1563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1563_run16.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a9439043))).map Grid.toRows)
private def box17503_14_gram1563_run24 : Option (Grid 11) := box17503_14_gram1563_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run24_eq : (box17503_14_gram1563_run16.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a9439043)) = box17503_14_gram1563_run24 := by decide +kernel

private def box17503_14_gram1563_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1563_run24.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120))).map Grid.toRows)
private def box17503_14_gram1563_run32 : Option (Grid 11) := box17503_14_gram1563_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run32_eq : (box17503_14_gram1563_run24.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120)) = box17503_14_gram1563_run32 := by decide +kernel

private def box17503_14_gram1563_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1563_run32.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a271))).map Grid.toRows)
private def box17503_14_gram1563_run40 : Option (Grid 11) := box17503_14_gram1563_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run40_eq : (box17503_14_gram1563_run32.bind (run row17503Orientation.signs 8 0x1073706371a270926092637297626052973292a172a16571a271)) = box17503_14_gram1563_run40 := by decide +kernel

private def box17503_14_gram1563_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1563_run40.bind (run row17503Orientation.signs 5 0x1073706371a270926092))).map Grid.toRows)
private def box17503_14_gram1563_run48 : Option (Grid 11) := box17503_14_gram1563_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1563_run48_eq : (box17503_14_gram1563_run40.bind (run row17503Orientation.signs 5 0x1073706371a270926092)) = box17503_14_gram1563_run48 := by decide +kernel

private theorem box17503_14_gram1563_run : box17503_14_gram1562_left.bind (run row17503Orientation.signs 53 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3a94392a140a1a381a081a251803121a0) = box17503_14_gram1563_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3a94392a140a1a381a081a251803121a0 box17503_14_gram1563_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3 box17503_14_gram1563_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a251502121303210 box17503_14_gram1563_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a9439043 box17503_14_gram1563_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120 box17503_14_gram1563_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x1073706371a270926092637297626052973292a172a16571a271 box17503_14_gram1563_run40_eq (box17503_14_gram1563_run48_eq))))))

def box17503_14_gram1563 : Tree 11 := .close 53 0x1073706371a270926092637297626052973292a172a16571a27172616351a25132516521918021306120321032a993a8619471837083a94390439052605275a14351a25150212130321064a993a853a832a851a850a882a587a3a94392a140a1a381a081a251803121a0
private theorem box17503_14_gram1563_checked : box17503_14_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1562_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1563_run (by decide +kernel)

private def box17503_14_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1562_right.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a69782a5a94387a184a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1564_run0 : Option (Grid 11) := box17503_14_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run0_eq : (box17503_14_gram1562_right.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a69782a5a94387a184a140a1a381a0818031)) = box17503_14_gram1564_run0 := by decide +kernel

private def box17503_14_gram1564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1564_run0.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a697))).map Grid.toRows)
private def box17503_14_gram1564_run8 : Option (Grid 11) := box17503_14_gram1564_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run8_eq : (box17503_14_gram1564_run0.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a697)) = box17503_14_gram1564_run8 := by decide +kernel

private def box17503_14_gram1564_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1564_run8.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a2103210))).map Grid.toRows)
private def box17503_14_gram1564_run16 : Option (Grid 11) := box17503_14_gram1564_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run16_eq : (box17503_14_gram1564_run8.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a2103210)) = box17503_14_gram1564_run16 := by decide +kernel

private def box17503_14_gram1564_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1564_run16.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a1))).map Grid.toRows)
private def box17503_14_gram1564_run24 : Option (Grid 11) := box17503_14_gram1564_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run24_eq : (box17503_14_gram1564_run16.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a1)) = box17503_14_gram1564_run24 := by decide +kernel

private def box17503_14_gram1564_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1564_run24.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a8))).map Grid.toRows)
private def box17503_14_gram1564_run32 : Option (Grid 11) := box17503_14_gram1564_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run32_eq : (box17503_14_gram1564_run24.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a8)) = box17503_14_gram1564_run32 := by decide +kernel

private def box17503_14_gram1564_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1564_run32.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941))).map Grid.toRows)
private def box17503_14_gram1564_run40 : Option (Grid 11) := box17503_14_gram1564_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run40_eq : (box17503_14_gram1564_run32.bind (run row17503Orientation.signs 8 0x80646092648264529052605292a1a2514251a941)) = box17503_14_gram1564_run40 := by decide +kernel

private def box17503_14_gram1564_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1564_run40.bind (run row17503Orientation.signs 2 0x80646092))).map Grid.toRows)
private def box17503_14_gram1564_run48 : Option (Grid 11) := box17503_14_gram1564_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1564_run48_eq : (box17503_14_gram1564_run40.bind (run row17503Orientation.signs 2 0x80646092)) = box17503_14_gram1564_run48 := by decide +kernel

private theorem box17503_14_gram1564_run : box17503_14_gram1562_right.bind (run row17503Orientation.signs 50 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a69782a5a94387a184a140a1a381a0818031) = box17503_14_gram1564_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a69782a5a94387a184a140a1a381a0818031 box17503_14_gram1564_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a697 box17503_14_gram1564_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a2103210 box17503_14_gram1564_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a1 box17503_14_gram1564_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a8 box17503_14_gram1564_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x80646092648264529052605292a1a2514251a941 box17503_14_gram1564_run40_eq (box17503_14_gram1564_run48_eq))))))

def box17503_14_gram1564 : Tree 11 := .close 50 0x80646092648264529052605292a1a2514251a941823140315021869091802130321032a86598509882a582959052605254a192a190814351a251503150212130a210321095a853a832a891a851a8659886a7a69782a5a94387a184a140a1a381a0818031
private theorem box17503_14_gram1564_checked : box17503_14_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1562_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1564_run (by decide +kernel)

def box17503_14_gram1562 : Tree 11 := .split 35 0xa25121a0a25121a0a285829592a1a251a041403121a06598a2854351a251a0414031215095a8829554a192a14351a251a9415031215095a893a853a891a851a850a886a7a381 1 8 (194676495040075) box17503_14_gram1563 box17503_14_gram1564
private theorem box17503_14_gram1562_checked : box17503_14_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1560_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1562_run box17503_14_gram1562_left_eq box17503_14_gram1562_right_eq box17503_14_gram1563_checked box17503_14_gram1564_checked

def box17503_14_gram1560 : Tree 11 := .split 17 0xa25121505043a041403154a14351a94153a891a851a891a451a487a154a1a381a081 8 10 (-83546809029229) box17503_14_gram1561 box17503_14_gram1562
private theorem box17503_14_gram1560_checked : box17503_14_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1552_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1560_run box17503_14_gram1560_left_eq box17503_14_gram1560_right_eq box17503_14_gram1561_checked box17503_14_gram1562_checked

def box17503_14_gram1552 : Tree 11 := .split 9 0x954354a1903153a851a8a381438184318031 1 10 (120531725100087) box17503_14_gram1553 box17503_14_gram1560
private theorem box17503_14_gram1552_checked : box17503_14_gram1552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1540_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1552_run box17503_14_gram1552_left_eq box17503_14_gram1552_right_eq box17503_14_gram1553_checked box17503_14_gram1560_checked

def box17503_14_gram1540 : Tree 11 := .split 0 0x0 1 8 (188687280159868) box17503_14_gram1541 box17503_14_gram1552
theorem box17503_14_gram1540_checked : box17503_14_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1522_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1540_run box17503_14_gram1540_left_eq box17503_14_gram1540_right_eq box17503_14_gram1541_checked box17503_14_gram1552_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
