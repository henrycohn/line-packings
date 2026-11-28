module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box10.Bounds

/-! # Gram checks for row 17503 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_10_gram1691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1690_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_10_gram1691_run0 : Option (Grid 11) := box17503_10_gram1691_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1691_run0_eq : (box17503_10_gram1690_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_10_gram1691_run0 := by decide +kernel

private theorem box17503_10_gram1691_run : box17503_10_gram1690_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_10_gram1691_run0 :=
  box17503_10_gram1691_run0_eq

private def box17503_10_gram1691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1691_run0 0 0 1 10 (161370278254329) false).map Grid.toRows)
private def box17503_10_gram1691_left : Option (Grid 11) := box17503_10_gram1691_leftRows.map Grid.ofRows
private theorem box17503_10_gram1691_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1691_run0 0 0 1 10 (161370278254329) false = box17503_10_gram1691_left := by decide +kernel

private def box17503_10_gram1691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1691_run0 0 0 1 10 (161370278254329) true).map Grid.toRows)
private def box17503_10_gram1691_right : Option (Grid 11) := box17503_10_gram1691_rightRows.map Grid.ofRows
private theorem box17503_10_gram1691_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1691_run0 0 0 1 10 (161370278254329) true = box17503_10_gram1691_right := by decide +kernel

private def box17503_10_gram1692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1691_left.bind (run row17503Orientation.signs 6 0x54a151a454a151a851a4a031))).map Grid.toRows)
private def box17503_10_gram1692_run0 : Option (Grid 11) := box17503_10_gram1692_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1692_run0_eq : (box17503_10_gram1691_left.bind (run row17503Orientation.signs 6 0x54a151a454a151a851a4a031)) = box17503_10_gram1692_run0 := by decide +kernel

private theorem box17503_10_gram1692_run : box17503_10_gram1691_left.bind (run row17503Orientation.signs 6 0x54a151a454a151a851a4a031) = box17503_10_gram1692_run0 :=
  box17503_10_gram1692_run0_eq

private def box17503_10_gram1692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1692_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1692_left : Option (Grid 11) := box17503_10_gram1692_leftRows.map Grid.ofRows
private theorem box17503_10_gram1692_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1692_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1692_left := by decide +kernel

private def box17503_10_gram1692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1692_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1692_right : Option (Grid 11) := box17503_10_gram1692_rightRows.map Grid.ofRows
private theorem box17503_10_gram1692_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1692_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1692_right := by decide +kernel

private def box17503_10_gram1693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1692_left.bind (run row17503Orientation.signs 7 0x903184a591a49381a94191a491a8))).map Grid.toRows)
private def box17503_10_gram1693_run0 : Option (Grid 11) := box17503_10_gram1693_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1693_run0_eq : (box17503_10_gram1692_left.bind (run row17503Orientation.signs 7 0x903184a591a49381a94191a491a8)) = box17503_10_gram1693_run0 := by decide +kernel

private theorem box17503_10_gram1693_run : box17503_10_gram1692_left.bind (run row17503Orientation.signs 7 0x903184a591a49381a94191a491a8) = box17503_10_gram1693_run0 :=
  box17503_10_gram1693_run0_eq

private def box17503_10_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1693_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1693_left : Option (Grid 11) := box17503_10_gram1693_leftRows.map Grid.ofRows
private theorem box17503_10_gram1693_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1693_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1693_left := by decide +kernel

private def box17503_10_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1693_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1693_right : Option (Grid 11) := box17503_10_gram1693_rightRows.map Grid.ofRows
private theorem box17503_10_gram1693_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1693_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1693_right := by decide +kernel

private def box17503_10_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1693_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a251215053a851a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_10_gram1694_run0 : Option (Grid 11) := box17503_10_gram1694_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1694_run0_eq : (box17503_10_gram1693_left.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a251215053a851a850a884a1a3819381a0818031)) = box17503_10_gram1694_run0 := by decide +kernel

private def box17503_10_gram1694_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1694_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a2512150))).map Grid.toRows)
private def box17503_10_gram1694_run8 : Option (Grid 11) := box17503_10_gram1694_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1694_run8_eq : (box17503_10_gram1694_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a2512150)) = box17503_10_gram1694_run8 := by decide +kernel

private def box17503_10_gram1694_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1694_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a943))).map Grid.toRows)
private def box17503_10_gram1694_run16 : Option (Grid 11) := box17503_10_gram1694_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1694_run16_eq : (box17503_10_gram1694_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a943)) = box17503_10_gram1694_run16 := by decide +kernel

private def box17503_10_gram1694_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1694_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a285))).map Grid.toRows)
private def box17503_10_gram1694_run24 : Option (Grid 11) := box17503_10_gram1694_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1694_run24_eq : (box17503_10_gram1694_run16.bind (run row17503Orientation.signs 8 0x312032a921a993a8a2988295928591a4a9419180a285)) = box17503_10_gram1694_run24 := by decide +kernel

private def box17503_10_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1694_run24.bind (run row17503Orientation.signs 3 0x312032a921a9))).map Grid.toRows)
private def box17503_10_gram1694_run32 : Option (Grid 11) := box17503_10_gram1694_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1694_run32_eq : (box17503_10_gram1694_run24.bind (run row17503Orientation.signs 3 0x312032a921a9)) = box17503_10_gram1694_run32 := by decide +kernel

private theorem box17503_10_gram1694_run : box17503_10_gram1693_left.bind (run row17503Orientation.signs 35 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a251215053a851a850a884a1a3819381a0818031) = box17503_10_gram1694_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a251215053a851a850a884a1a3819381a0818031 box17503_10_gram1694_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a2512150 box17503_10_gram1694_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a943 box17503_10_gram1694_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x312032a921a993a8a2988295928591a4a9419180a285 box17503_10_gram1694_run24_eq (box17503_10_gram1694_run32_eq))))

def box17503_10_gram1694 : Tree 11 := .close 35 0x312032a921a993a8a2988295928591a4a9419180a2859052908182a095a8a285928591a4a94382a095a893a8a94395434381a251215053a851a850a884a1a3819381a0818031
private theorem box17503_10_gram1694_checked : box17503_10_gram1694.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1693_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1694_run (by decide +kernel)

private def box17503_10_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1693_right.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a851a850a884a150a1a381a08184318031))).map Grid.toRows)
private def box17503_10_gram1695_run0 : Option (Grid 11) := box17503_10_gram1695_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1695_run0_eq : (box17503_10_gram1693_right.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a851a850a884a150a1a381a08184318031)) = box17503_10_gram1695_run0 := by decide +kernel

private def box17503_10_gram1695_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a8))).map Grid.toRows)
private def box17503_10_gram1695_run8 : Option (Grid 11) := box17503_10_gram1695_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1695_run8_eq : (box17503_10_gram1695_run0.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a8)) = box17503_10_gram1695_run8 := by decide +kernel

private def box17503_10_gram1695_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_run8.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a943))).map Grid.toRows)
private def box17503_10_gram1695_run16 : Option (Grid 11) := box17503_10_gram1695_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1695_run16_eq : (box17503_10_gram1695_run8.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a943)) = box17503_10_gram1695_run16 := by decide +kernel

private def box17503_10_gram1695_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_run16.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a2858295))).map Grid.toRows)
private def box17503_10_gram1695_run24 : Option (Grid 11) := box17503_10_gram1695_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1695_run24_eq : (box17503_10_gram1695_run16.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a2858295)) = box17503_10_gram1695_run24 := by decide +kernel

private def box17503_10_gram1695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_run24.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a8))).map Grid.toRows)
private def box17503_10_gram1695_run32 : Option (Grid 11) := box17503_10_gram1695_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1695_run32_eq : (box17503_10_gram1695_run24.bind (run row17503Orientation.signs 8 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a8)) = box17503_10_gram1695_run32 := by decide +kernel

private def box17503_10_gram1695_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_run32.bind (run row17503Orientation.signs 7 0x829592a1a285829592a195a893a8))).map Grid.toRows)
private def box17503_10_gram1695_run40 : Option (Grid 11) := box17503_10_gram1695_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1695_run40_eq : (box17503_10_gram1695_run32.bind (run row17503Orientation.signs 7 0x829592a1a285829592a195a893a8)) = box17503_10_gram1695_run40 := by decide +kernel

private theorem box17503_10_gram1695_run : box17503_10_gram1693_right.bind (run row17503Orientation.signs 47 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a851a850a884a150a1a381a08184318031) = box17503_10_gram1695_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a851a850a884a150a1a381a08184318031 box17503_10_gram1695_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a8 box17503_10_gram1695_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a943 box17503_10_gram1695_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a2858295 box17503_10_gram1695_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a8 box17503_10_gram1695_run32_eq (box17503_10_gram1695_run40_eq)))))

private def box17503_10_gram1695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1695_run40 0 0 1 10 (155107616354001) false).map Grid.toRows)
private def box17503_10_gram1695_left : Option (Grid 11) := box17503_10_gram1695_leftRows.map Grid.ofRows
private theorem box17503_10_gram1695_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1695_run40 0 0 1 10 (155107616354001) false = box17503_10_gram1695_left := by decide +kernel

private def box17503_10_gram1695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1695_run40 0 0 1 10 (155107616354001) true).map Grid.toRows)
private def box17503_10_gram1695_right : Option (Grid 11) := box17503_10_gram1695_rightRows.map Grid.ofRows
private theorem box17503_10_gram1695_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1695_run40 0 0 1 10 (155107616354001) true = box17503_10_gram1695_right := by decide +kernel

private def box17503_10_gram1696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_left.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943905284a154a192a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1696_run0 : Option (Grid 11) := box17503_10_gram1696_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run0_eq : (box17503_10_gram1695_left.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943905284a154a192a140a1a381a081a251)) = box17503_10_gram1696_run0 := by decide +kernel

private def box17503_10_gram1696_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1696_run0.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943))).map Grid.toRows)
private def box17503_10_gram1696_run8 : Option (Grid 11) := box17503_10_gram1696_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run8_eq : (box17503_10_gram1696_run0.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943)) = box17503_10_gram1696_run8 := by decide +kernel

private def box17503_10_gram1696_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1696_run8.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a8))).map Grid.toRows)
private def box17503_10_gram1696_run16 : Option (Grid 11) := box17503_10_gram1696_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run16_eq : (box17503_10_gram1696_run8.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a8)) = box17503_10_gram1696_run16 := by decide +kernel

private def box17503_10_gram1696_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1696_run16.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a1))).map Grid.toRows)
private def box17503_10_gram1696_run24 : Option (Grid 11) := box17503_10_gram1696_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run24_eq : (box17503_10_gram1696_run16.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a1)) = box17503_10_gram1696_run24 := by decide +kernel

private def box17503_10_gram1696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1696_run24.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a8))).map Grid.toRows)
private def box17503_10_gram1696_run32 : Option (Grid 11) := box17503_10_gram1696_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run32_eq : (box17503_10_gram1696_run24.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a8)) = box17503_10_gram1696_run32 := by decide +kernel

private def box17503_10_gram1696_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1696_run32.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a1))).map Grid.toRows)
private def box17503_10_gram1696_run40 : Option (Grid 11) := box17503_10_gram1696_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run40_eq : (box17503_10_gram1696_run32.bind (run row17503Orientation.signs 8 0x984084208410421082a921a9409882a5a28591a4905292a142a1)) = box17503_10_gram1696_run40 := by decide +kernel

private def box17503_10_gram1696_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1696_run40.bind (run row17503Orientation.signs 5 0x984084208410421082a9))).map Grid.toRows)
private def box17503_10_gram1696_run48 : Option (Grid 11) := box17503_10_gram1696_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1696_run48_eq : (box17503_10_gram1696_run40.bind (run row17503Orientation.signs 5 0x984084208410421082a9)) = box17503_10_gram1696_run48 := by decide +kernel

private theorem box17503_10_gram1696_run : box17503_10_gram1695_left.bind (run row17503Orientation.signs 53 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943905284a154a192a140a1a381a081a251) = box17503_10_gram1696_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943905284a154a192a140a1a381a081a251 box17503_10_gram1696_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943 box17503_10_gram1696_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a8 box17503_10_gram1696_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a1 box17503_10_gram1696_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a8 box17503_10_gram1696_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x984084208410421082a921a9409882a5a28591a4905292a142a1 box17503_10_gram1696_run40_eq (box17503_10_gram1696_run48_eq))))))

def box17503_10_gram1696 : Tree 11 := .close 53 0x984084208410421082a921a9409882a5a28591a4905292a142a19081a2514251a94191802180213095a832a88295a28591a451a4a943905254a192a143819081a25182a09180215095a893a851a850a88295a28591a451a4a943905284a154a192a140a1a381a081a251
private theorem box17503_10_gram1696_checked : box17503_10_gram1696.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1695_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1696_run (by decide +kernel)

private def box17503_10_gram1697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1695_right.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a492a3a94384a154a140a1a381a081a031))).map Grid.toRows)
private def box17503_10_gram1697_run0 : Option (Grid 11) := box17503_10_gram1697_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1697_run0_eq : (box17503_10_gram1695_right.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a492a3a94384a154a140a1a381a081a031)) = box17503_10_gram1697_run0 := by decide +kernel

private def box17503_10_gram1697_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1697_run0.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a4))).map Grid.toRows)
private def box17503_10_gram1697_run8 : Option (Grid 11) := box17503_10_gram1697_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1697_run8_eq : (box17503_10_gram1697_run0.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a4)) = box17503_10_gram1697_run8 := by decide +kernel

private def box17503_10_gram1697_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1697_run8.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381))).map Grid.toRows)
private def box17503_10_gram1697_run16 : Option (Grid 11) := box17503_10_gram1697_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1697_run16_eq : (box17503_10_gram1697_run8.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381)) = box17503_10_gram1697_run16 := by decide +kernel

private def box17503_10_gram1697_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1697_run16.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295))).map Grid.toRows)
private def box17503_10_gram1697_run24 : Option (Grid 11) := box17503_10_gram1697_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1697_run24_eq : (box17503_10_gram1697_run16.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295)) = box17503_10_gram1697_run24 := by decide +kernel

private def box17503_10_gram1697_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1697_run24.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a25182519180))).map Grid.toRows)
private def box17503_10_gram1697_run32 : Option (Grid 11) := box17503_10_gram1697_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1697_run32_eq : (box17503_10_gram1697_run24.bind (run row17503Orientation.signs 8 0x20969076609460844093869260929052605297a192a19081a25182519180)) = box17503_10_gram1697_run32 := by decide +kernel

private def box17503_10_gram1697_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1697_run32.bind (run row17503Orientation.signs 7 0x2096907660946084409386926092))).map Grid.toRows)
private def box17503_10_gram1697_run40 : Option (Grid 11) := box17503_10_gram1697_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1697_run40_eq : (box17503_10_gram1697_run32.bind (run row17503Orientation.signs 7 0x2096907660946084409386926092)) = box17503_10_gram1697_run40 := by decide +kernel

private theorem box17503_10_gram1697_run : box17503_10_gram1695_right.bind (run row17503Orientation.signs 47 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a492a3a94384a154a140a1a381a081a031) = box17503_10_gram1697_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a492a3a94384a154a140a1a381a081a031 box17503_10_gram1697_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a4 box17503_10_gram1697_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381 box17503_10_gram1697_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295 box17503_10_gram1697_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x20969076609460844093869260929052605297a192a19081a25182519180 box17503_10_gram1697_run32_eq (box17503_10_gram1697_run40_eq)))))

def box17503_10_gram1697 : Tree 11 := .close 47 0x20969076609460844093869260929052605297a192a19081a251825191802130321064a993a832a8659882a58295a28591a451a4a943905254a192a14381a251215095a893a851a850a8829551a492a3a94384a154a140a1a381a081a031
private theorem box17503_10_gram1697_checked : box17503_10_gram1697.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1695_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1697_run (by decide +kernel)

def box17503_10_gram1695 : Tree 11 := .split 47 0x829592a1a285829592a195a893a8a285a94393a88295a94392a1908195a893a8a28591a4a943829592a1a285829592a1a251215095a893a891a451a4a94393a8a943954354a19381438153a891a851a850a884a150a1a381a08184318031 1 10 (155107616354001) box17503_10_gram1696 box17503_10_gram1697
private theorem box17503_10_gram1695_checked : box17503_10_gram1695.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1693_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1695_run box17503_10_gram1695_left_eq box17503_10_gram1695_right_eq box17503_10_gram1696_checked box17503_10_gram1697_checked

def box17503_10_gram1693 : Tree 11 := .split 7 0x903184a591a49381a94191a491a8 1 8 (162490318342379) box17503_10_gram1694 box17503_10_gram1695
private theorem box17503_10_gram1693_checked : box17503_10_gram1693.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1692_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1693_run box17503_10_gram1693_left_eq box17503_10_gram1693_right_eq box17503_10_gram1694_checked box17503_10_gram1695_checked

private def box17503_10_gram1698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1692_right.bind (run row17503Orientation.signs 8 0x91a4a251a94191a484a191a851a884a5))).map Grid.toRows)
private def box17503_10_gram1698_run0 : Option (Grid 11) := box17503_10_gram1698_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1698_run0_eq : (box17503_10_gram1692_right.bind (run row17503Orientation.signs 8 0x91a4a251a94191a484a191a851a884a5)) = box17503_10_gram1698_run0 := by decide +kernel

private theorem box17503_10_gram1698_run : box17503_10_gram1692_right.bind (run row17503Orientation.signs 8 0x91a4a251a94191a484a191a851a884a5) = box17503_10_gram1698_run0 :=
  box17503_10_gram1698_run0_eq

private def box17503_10_gram1698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1698_run0 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1698_left : Option (Grid 11) := box17503_10_gram1698_leftRows.map Grid.ofRows
private theorem box17503_10_gram1698_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1698_run0 0 0 1 8 (162490318342379) false = box17503_10_gram1698_left := by decide +kernel

private def box17503_10_gram1698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1698_run0 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1698_right : Option (Grid 11) := box17503_10_gram1698_rightRows.map Grid.ofRows
private theorem box17503_10_gram1698_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1698_run0 0 0 1 8 (162490318342379) true = box17503_10_gram1698_right := by decide +kernel

private def box17503_10_gram1699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1698_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1699_run0 : Option (Grid 11) := box17503_10_gram1699_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1699_run0_eq : (box17503_10_gram1698_left.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031)) = box17503_10_gram1699_run0 := by decide +kernel

private def box17503_10_gram1699_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1699_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a943))).map Grid.toRows)
private def box17503_10_gram1699_run8 : Option (Grid 11) := box17503_10_gram1699_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1699_run8_eq : (box17503_10_gram1699_run0.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a943)) = box17503_10_gram1699_run8 := by decide +kernel

private def box17503_10_gram1699_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1699_run8.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943))).map Grid.toRows)
private def box17503_10_gram1699_run16 : Option (Grid 11) := box17503_10_gram1699_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1699_run16_eq : (box17503_10_gram1699_run8.bind (run row17503Orientation.signs 8 0x841040989052928582a095a8a285a943)) = box17503_10_gram1699_run16 := by decide +kernel

private theorem box17503_10_gram1699_run : box17503_10_gram1698_left.bind (run row17503Orientation.signs 24 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031) = box17503_10_gram1699_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031 box17503_10_gram1699_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a943 box17503_10_gram1699_run8_eq (box17503_10_gram1699_run16_eq))

def box17503_10_gram1699 : Tree 11 := .close 24 0x841040989052928582a095a8a285a943954354a1438182a093a853a850a8a94384a140a1a981a38193814381a0818031
private theorem box17503_10_gram1699_checked : box17503_10_gram1699.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1698_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1699_run (by decide +kernel)

private def box17503_10_gram1700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1698_right.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a94384a150a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_10_gram1700_run0 : Option (Grid 11) := box17503_10_gram1700_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run0_eq : (box17503_10_gram1698_right.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a94384a150a140a1a38193814381a0818031)) = box17503_10_gram1700_run0 := by decide +kernel

private def box17503_10_gram1700_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run0.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a943))).map Grid.toRows)
private def box17503_10_gram1700_run8 : Option (Grid 11) := box17503_10_gram1700_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run8_eq : (box17503_10_gram1700_run0.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a943)) = box17503_10_gram1700_run8 := by decide +kernel

private def box17503_10_gram1700_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run8.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381))).map Grid.toRows)
private def box17503_10_gram1700_run16 : Option (Grid 11) := box17503_10_gram1700_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run16_eq : (box17503_10_gram1700_run8.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381)) = box17503_10_gram1700_run16 := by decide +kernel

private def box17503_10_gram1700_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run16.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a285))).map Grid.toRows)
private def box17503_10_gram1700_run24 : Option (Grid 11) := box17503_10_gram1700_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run24_eq : (box17503_10_gram1700_run16.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a285)) = box17503_10_gram1700_run24 := by decide +kernel

private def box17503_10_gram1700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run24.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a285))).map Grid.toRows)
private def box17503_10_gram1700_run32 : Option (Grid 11) := box17503_10_gram1700_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run32_eq : (box17503_10_gram1700_run24.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a285)) = box17503_10_gram1700_run32 := by decide +kernel

private def box17503_10_gram1700_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run32.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a285))).map Grid.toRows)
private def box17503_10_gram1700_run40 : Option (Grid 11) := box17503_10_gram1700_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run40_eq : (box17503_10_gram1700_run32.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a285)) = box17503_10_gram1700_run40 := by decide +kernel

private def box17503_10_gram1700_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run40.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a943))).map Grid.toRows)
private def box17503_10_gram1700_run48 : Option (Grid 11) := box17503_10_gram1700_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run48_eq : (box17503_10_gram1700_run40.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a943)) = box17503_10_gram1700_run48 := by decide +kernel

private def box17503_10_gram1700_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run48.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180))).map Grid.toRows)
private def box17503_10_gram1700_run56 : Option (Grid 11) := box17503_10_gram1700_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run56_eq : (box17503_10_gram1700_run48.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180)) = box17503_10_gram1700_run56 := by decide +kernel

private def box17503_10_gram1700_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run56.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285))).map Grid.toRows)
private def box17503_10_gram1700_run64 : Option (Grid 11) := box17503_10_gram1700_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run64_eq : (box17503_10_gram1700_run56.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285)) = box17503_10_gram1700_run64 := by decide +kernel

private def box17503_10_gram1700_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run64.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a9))).map Grid.toRows)
private def box17503_10_gram1700_run72 : Option (Grid 11) := box17503_10_gram1700_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run72_eq : (box17503_10_gram1700_run64.bind (run row17503Orientation.signs 8 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a9)) = box17503_10_gram1700_run72 := by decide +kernel

private def box17503_10_gram1700_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1700_run72.bind (run row17503Orientation.signs 6 0x90a2a092a93292a1a291a921))).map Grid.toRows)
private def box17503_10_gram1700_run80 : Option (Grid 11) := box17503_10_gram1700_run80Rows.map Grid.ofRows
private theorem box17503_10_gram1700_run80_eq : (box17503_10_gram1700_run72.bind (run row17503Orientation.signs 6 0x90a2a092a93292a1a291a921)) = box17503_10_gram1700_run80 := by decide +kernel

private theorem box17503_10_gram1700_run : box17503_10_gram1698_right.bind (run row17503Orientation.signs 86 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a94384a150a140a1a38193814381a0818031) = box17503_10_gram1700_run80 :=
  run_from_eq row17503Orientation.signs 8 78 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a94384a150a140a1a38193814381a0818031 box17503_10_gram1700_run0_eq (run_from_eq row17503Orientation.signs 8 70 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a943 box17503_10_gram1700_run8_eq (run_from_eq row17503Orientation.signs 8 62 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381 box17503_10_gram1700_run16_eq (run_from_eq row17503Orientation.signs 8 54 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a285 box17503_10_gram1700_run24_eq (run_from_eq row17503Orientation.signs 8 46 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a285 box17503_10_gram1700_run32_eq (run_from_eq row17503Orientation.signs 8 38 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a285 box17503_10_gram1700_run40_eq (run_from_eq row17503Orientation.signs 8 30 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a943 box17503_10_gram1700_run48_eq (run_from_eq row17503Orientation.signs 8 22 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180 box17503_10_gram1700_run56_eq (run_from_eq row17503Orientation.signs 8 14 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285 box17503_10_gram1700_run64_eq (run_from_eq row17503Orientation.signs 8 6 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a9 box17503_10_gram1700_run72_eq (box17503_10_gram1700_run80_eq))))))))))

def box17503_10_gram1700 : Tree 11 := .close 86 0x90a2a092a93292a1a291a921a28092809180218032402130a31082a932a990a8a2984298a09840988295a285928591a4905240a1a94182a084909180913095a893a8a098a285928591a4a94390439052438182a0849095a88295a2859285a9439052438182a0849095a8a2859285a943905282a095a893a88295a2859285a94382a095a893a8a94395434381a2519031215093a853a851a850a8a94384a150a140a1a38193814381a0818031
private theorem box17503_10_gram1700_checked : box17503_10_gram1700.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1698_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1700_run (by decide +kernel)

def box17503_10_gram1698 : Tree 11 := .split 8 0x91a4a251a94191a484a191a851a884a5 1 8 (162490318342379) box17503_10_gram1699 box17503_10_gram1700
private theorem box17503_10_gram1698_checked : box17503_10_gram1698.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1692_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1698_run box17503_10_gram1698_left_eq box17503_10_gram1698_right_eq box17503_10_gram1699_checked box17503_10_gram1700_checked

def box17503_10_gram1692 : Tree 11 := .split 6 0x54a151a454a151a851a4a031 8 10 (-61167687849078) box17503_10_gram1693 box17503_10_gram1698
private theorem box17503_10_gram1692_checked : box17503_10_gram1692.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1691_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1692_run box17503_10_gram1692_left_eq box17503_10_gram1692_right_eq box17503_10_gram1693_checked box17503_10_gram1698_checked

private def box17503_10_gram1701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1691_right.bind (run row17503Orientation.signs 8 0x51a484a591a454a19381a94191a851a851a484a1a031))).map Grid.toRows)
private def box17503_10_gram1701_run0 : Option (Grid 11) := box17503_10_gram1701_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1701_run0_eq : (box17503_10_gram1691_right.bind (run row17503Orientation.signs 8 0x51a484a591a454a19381a94191a851a851a484a1a031)) = box17503_10_gram1701_run0 := by decide +kernel

private def box17503_10_gram1701_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1701_run0.bind (run row17503Orientation.signs 3 0x51a484a591a4))).map Grid.toRows)
private def box17503_10_gram1701_run8 : Option (Grid 11) := box17503_10_gram1701_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1701_run8_eq : (box17503_10_gram1701_run0.bind (run row17503Orientation.signs 3 0x51a484a591a4)) = box17503_10_gram1701_run8 := by decide +kernel

private theorem box17503_10_gram1701_run : box17503_10_gram1691_right.bind (run row17503Orientation.signs 11 0x51a484a591a454a19381a94191a851a851a484a1a031) = box17503_10_gram1701_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x51a484a591a454a19381a94191a851a851a484a1a031 box17503_10_gram1701_run0_eq (box17503_10_gram1701_run8_eq)

private def box17503_10_gram1701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1701_run8 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1701_left : Option (Grid 11) := box17503_10_gram1701_leftRows.map Grid.ofRows
private theorem box17503_10_gram1701_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1701_run8 0 0 8 10 (-61167687849078) false = box17503_10_gram1701_left := by decide +kernel

private def box17503_10_gram1701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1701_run8 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1701_right : Option (Grid 11) := box17503_10_gram1701_rightRows.map Grid.ofRows
private theorem box17503_10_gram1701_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1701_run8 0 0 8 10 (-61167687849078) true = box17503_10_gram1701_right := by decide +kernel

private def box17503_10_gram1702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1701_left.bind (run row17503Orientation.signs 8 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a851a891a484a150a140a1a981a381a081))).map Grid.toRows)
private def box17503_10_gram1702_run0 : Option (Grid 11) := box17503_10_gram1702_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1702_run0_eq : (box17503_10_gram1701_left.bind (run row17503Orientation.signs 8 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a851a891a484a150a140a1a981a381a081)) = box17503_10_gram1702_run0 := by decide +kernel

private def box17503_10_gram1702_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1702_run0.bind (run row17503Orientation.signs 8 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a8))).map Grid.toRows)
private def box17503_10_gram1702_run8 : Option (Grid 11) := box17503_10_gram1702_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1702_run8_eq : (box17503_10_gram1702_run0.bind (run row17503Orientation.signs 8 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a8)) = box17503_10_gram1702_run8 := by decide +kernel

private def box17503_10_gram1702_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1702_run8.bind (run row17503Orientation.signs 7 0x93a884a551a454a1a941903191a4))).map Grid.toRows)
private def box17503_10_gram1702_run16 : Option (Grid 11) := box17503_10_gram1702_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1702_run16_eq : (box17503_10_gram1702_run8.bind (run row17503Orientation.signs 7 0x93a884a551a454a1a941903191a4)) = box17503_10_gram1702_run16 := by decide +kernel

private theorem box17503_10_gram1702_run : box17503_10_gram1701_left.bind (run row17503Orientation.signs 23 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a851a891a484a150a140a1a981a381a081) = box17503_10_gram1702_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a851a891a484a150a140a1a981a381a081 box17503_10_gram1702_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a8 box17503_10_gram1702_run8_eq (box17503_10_gram1702_run16_eq))

private def box17503_10_gram1702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1702_run16 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1702_left : Option (Grid 11) := box17503_10_gram1702_leftRows.map Grid.ofRows
private theorem box17503_10_gram1702_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1702_run16 0 0 1 8 (162490318342379) false = box17503_10_gram1702_left := by decide +kernel

private def box17503_10_gram1702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1702_run16 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1702_right : Option (Grid 11) := box17503_10_gram1702_rightRows.map Grid.ofRows
private theorem box17503_10_gram1702_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1702_run16 0 0 1 8 (162490318342379) true = box17503_10_gram1702_right := by decide +kernel

private def box17503_10_gram1703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1702_left.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a851a850a8a94384a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1703_run0 : Option (Grid 11) := box17503_10_gram1703_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1703_run0_eq : (box17503_10_gram1702_left.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a851a850a8a94384a1a3814381a0818031)) = box17503_10_gram1703_run0 := by decide +kernel

private def box17503_10_gram1703_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1703_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a8))).map Grid.toRows)
private def box17503_10_gram1703_run8 : Option (Grid 11) := box17503_10_gram1703_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1703_run8_eq : (box17503_10_gram1703_run0.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a8)) = box17503_10_gram1703_run8 := by decide +kernel

private def box17503_10_gram1703_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1703_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943))).map Grid.toRows)
private def box17503_10_gram1703_run16 : Option (Grid 11) := box17503_10_gram1703_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1703_run16_eq : (box17503_10_gram1703_run8.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943)) = box17503_10_gram1703_run16 := by decide +kernel

private def box17503_10_gram1703_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1703_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a251218021303210))).map Grid.toRows)
private def box17503_10_gram1703_run24 : Option (Grid 11) := box17503_10_gram1703_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1703_run24_eq : (box17503_10_gram1703_run16.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a251218021303210)) = box17503_10_gram1703_run24 := by decide +kernel

private def box17503_10_gram1703_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1703_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a285))).map Grid.toRows)
private def box17503_10_gram1703_run32 : Option (Grid 11) := box17503_10_gram1703_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1703_run32_eq : (box17503_10_gram1703_run24.bind (run row17503Orientation.signs 8 0xa291a921a28091802130321032a882a58295a285)) = box17503_10_gram1703_run32 := by decide +kernel

private def box17503_10_gram1703_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1703_run32.bind (run row17503Orientation.signs 2 0xa291a921))).map Grid.toRows)
private def box17503_10_gram1703_run40 : Option (Grid 11) := box17503_10_gram1703_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1703_run40_eq : (box17503_10_gram1703_run32.bind (run row17503Orientation.signs 2 0xa291a921)) = box17503_10_gram1703_run40 := by decide +kernel

private theorem box17503_10_gram1703_run : box17503_10_gram1702_left.bind (run row17503Orientation.signs 42 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a851a850a8a94384a1a3814381a0818031) = box17503_10_gram1703_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a851a850a8a94384a1a3814381a0818031 box17503_10_gram1703_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a8 box17503_10_gram1703_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943 box17503_10_gram1703_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a251218021303210 box17503_10_gram1703_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a921a28091802130321032a882a58295a285 box17503_10_gram1703_run32_eq (box17503_10_gram1703_run40_eq)))))

def box17503_10_gram1703 : Tree 11 := .close 42 0xa291a921a28091802130321032a882a58295a28591a4a943905292a1a25121802130321095a893a882a58295329591a492a3a943a251215095a893a8a943438193a853a851a850a8a94384a1a3814381a0818031
private theorem box17503_10_gram1703_checked : box17503_10_gram1703.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1702_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1703_run (by decide +kernel)

private def box17503_10_gram1704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1702_right.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3a94387a184a1a3814381a08184318031))).map Grid.toRows)
private def box17503_10_gram1704_run0 : Option (Grid 11) := box17503_10_gram1704_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1704_run0_eq : (box17503_10_gram1702_right.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3a94387a184a1a3814381a08184318031)) = box17503_10_gram1704_run0 := by decide +kernel

private def box17503_10_gram1704_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1704_run0.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3))).map Grid.toRows)
private def box17503_10_gram1704_run8 : Option (Grid 11) := box17503_10_gram1704_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1704_run8_eq : (box17503_10_gram1704_run0.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3)) = box17503_10_gram1704_run8 := by decide +kernel

private def box17503_10_gram1704_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1704_run8.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381))).map Grid.toRows)
private def box17503_10_gram1704_run16 : Option (Grid 11) := box17503_10_gram1704_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1704_run16_eq : (box17503_10_gram1704_run8.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381)) = box17503_10_gram1704_run16 := by decide +kernel

private def box17503_10_gram1704_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1704_run16.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5))).map Grid.toRows)
private def box17503_10_gram1704_run24 : Option (Grid 11) := box17503_10_gram1704_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1704_run24_eq : (box17503_10_gram1704_run16.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5)) = box17503_10_gram1704_run24 := by decide +kernel

private def box17503_10_gram1704_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1704_run24.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a2519231))).map Grid.toRows)
private def box17503_10_gram1704_run32 : Option (Grid 11) := box17503_10_gram1704_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1704_run32_eq : (box17503_10_gram1704_run24.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296829592a382a3a29390529081a2519231)) = box17503_10_gram1704_run32 := by decide +kernel

private def box17503_10_gram1704_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1704_run32.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296))).map Grid.toRows)
private def box17503_10_gram1704_run40 : Option (Grid 11) := box17503_10_gram1704_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1704_run40_eq : (box17503_10_gram1704_run32.bind (run row17503Orientation.signs 8 0x93213290324021309320321032a84296)) = box17503_10_gram1704_run40 := by decide +kernel

private theorem box17503_10_gram1704_run : box17503_10_gram1702_right.bind (run row17503Orientation.signs 48 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3a94387a184a1a3814381a08184318031) = box17503_10_gram1704_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3a94387a184a1a3814381a08184318031 box17503_10_gram1704_run0_eq (run_from_eq row17503Orientation.signs 8 32 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3 box17503_10_gram1704_run8_eq (run_from_eq row17503Orientation.signs 8 24 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381 box17503_10_gram1704_run16_eq (run_from_eq row17503Orientation.signs 8 16 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5 box17503_10_gram1704_run24_eq (run_from_eq row17503Orientation.signs 8 8 0x93213290324021309320321032a84296829592a382a3a29390529081a2519231 box17503_10_gram1704_run32_eq (box17503_10_gram1704_run40_eq)))))

def box17503_10_gram1704 : Tree 11 := .close 48 0x93213290324021309320321032a84296829592a382a3a29390529081a251923164802130321095a893a832a886a782a5829591a451a4a943605254a192a14381a251215095a893a891a851a850a884a3a94387a184a1a3814381a08184318031
private theorem box17503_10_gram1704_checked : box17503_10_gram1704.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1702_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1704_run (by decide +kernel)

def box17503_10_gram1702 : Tree 11 := .split 23 0x93a884a551a454a1a941903191a451a4954354a193814381a94153a891a851a891a484a150a140a1a981a381a081 1 8 (162490318342379) box17503_10_gram1703 box17503_10_gram1704
private theorem box17503_10_gram1702_checked : box17503_10_gram1702.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1701_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1702_run box17503_10_gram1702_left_eq box17503_10_gram1702_right_eq box17503_10_gram1703_checked box17503_10_gram1704_checked

private def box17503_10_gram1705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1701_right.bind (run row17503Orientation.signs 8 0xa251903193a884a554a151a454a1a94153a891a851a8a381))).map Grid.toRows)
private def box17503_10_gram1705_run0 : Option (Grid 11) := box17503_10_gram1705_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1705_run0_eq : (box17503_10_gram1701_right.bind (run row17503Orientation.signs 8 0xa251903193a884a554a151a454a1a94153a891a851a8a381)) = box17503_10_gram1705_run0 := by decide +kernel

private def box17503_10_gram1705_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1705_run0.bind (run row17503Orientation.signs 4 0xa251903193a884a5))).map Grid.toRows)
private def box17503_10_gram1705_run8 : Option (Grid 11) := box17503_10_gram1705_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1705_run8_eq : (box17503_10_gram1705_run0.bind (run row17503Orientation.signs 4 0xa251903193a884a5)) = box17503_10_gram1705_run8 := by decide +kernel

private theorem box17503_10_gram1705_run : box17503_10_gram1701_right.bind (run row17503Orientation.signs 12 0xa251903193a884a554a151a454a1a94153a891a851a8a381) = box17503_10_gram1705_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa251903193a884a554a151a454a1a94153a891a851a8a381 box17503_10_gram1705_run0_eq (box17503_10_gram1705_run8_eq)

private def box17503_10_gram1705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1705_run8 0 0 1 8 (162490318342379) false).map Grid.toRows)
private def box17503_10_gram1705_left : Option (Grid 11) := box17503_10_gram1705_leftRows.map Grid.ofRows
private theorem box17503_10_gram1705_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1705_run8 0 0 1 8 (162490318342379) false = box17503_10_gram1705_left := by decide +kernel

private def box17503_10_gram1705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1705_run8 0 0 1 8 (162490318342379) true).map Grid.toRows)
private def box17503_10_gram1705_right : Option (Grid 11) := box17503_10_gram1705_rightRows.map Grid.ofRows
private theorem box17503_10_gram1705_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1705_run8 0 0 1 8 (162490318342379) true = box17503_10_gram1705_right := by decide +kernel

private def box17503_10_gram1706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1705_left.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a9439543504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_10_gram1706_run0 : Option (Grid 11) := box17503_10_gram1706_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1706_run0_eq : (box17503_10_gram1705_left.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a9439543504384a140a1a3814381a0818031)) = box17503_10_gram1706_run0 := by decide +kernel

private def box17503_10_gram1706_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1706_run0.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a943))).map Grid.toRows)
private def box17503_10_gram1706_run8 : Option (Grid 11) := box17503_10_gram1706_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1706_run8_eq : (box17503_10_gram1706_run0.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a943)) = box17503_10_gram1706_run8 := by decide +kernel

private def box17503_10_gram1706_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1706_run8.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a285))).map Grid.toRows)
private def box17503_10_gram1706_run16 : Option (Grid 11) := box17503_10_gram1706_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1706_run16_eq : (box17503_10_gram1706_run8.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a285)) = box17503_10_gram1706_run16 := by decide +kernel

private def box17503_10_gram1706_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1706_run16.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a285))).map Grid.toRows)
private def box17503_10_gram1706_run24 : Option (Grid 11) := box17503_10_gram1706_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1706_run24_eq : (box17503_10_gram1706_run16.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a285)) = box17503_10_gram1706_run24 := by decide +kernel

private def box17503_10_gram1706_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1706_run24.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a94390524381))).map Grid.toRows)
private def box17503_10_gram1706_run32 : Option (Grid 11) := box17503_10_gram1706_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1706_run32_eq : (box17503_10_gram1706_run24.bind (run row17503Orientation.signs 8 0x9321329021309320321032a993a890a821988295a28591a4a94390524381)) = box17503_10_gram1706_run32 := by decide +kernel

private def box17503_10_gram1706_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1706_run32.bind (run row17503Orientation.signs 7 0x9321329021309320321032a993a8))).map Grid.toRows)
private def box17503_10_gram1706_run40 : Option (Grid 11) := box17503_10_gram1706_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1706_run40_eq : (box17503_10_gram1706_run32.bind (run row17503Orientation.signs 7 0x9321329021309320321032a993a8)) = box17503_10_gram1706_run40 := by decide +kernel

private theorem box17503_10_gram1706_run : box17503_10_gram1705_left.bind (run row17503Orientation.signs 47 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a9439543504384a140a1a3814381a0818031) = box17503_10_gram1706_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a9439543504384a140a1a3814381a0818031 box17503_10_gram1706_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a943 box17503_10_gram1706_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a285 box17503_10_gram1706_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a285 box17503_10_gram1706_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x9321329021309320321032a993a890a821988295a28591a4a94390524381 box17503_10_gram1706_run32_eq (box17503_10_gram1706_run40_eq)))))

def box17503_10_gram1706 : Tree 11 := .close 47 0x9321329021309320321032a993a890a821988295a28591a4a9439052438182a084909180213095a832a88295a2859285a943905282a095a893a890a8a2859285a943438182a095a893a850a8a9439543504384a140a1a3814381a0818031
private theorem box17503_10_gram1706_checked : box17503_10_gram1706.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1705_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1706_run (by decide +kernel)

private def box17503_10_gram1707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1705_right.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_10_gram1707_run0 : Option (Grid 11) := box17503_10_gram1707_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1707_run0_eq : (box17503_10_gram1705_right.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a1a3814381a08150818031)) = box17503_10_gram1707_run0 := by decide +kernel

private def box17503_10_gram1707_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1707_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8))).map Grid.toRows)
private def box17503_10_gram1707_run8 : Option (Grid 11) := box17503_10_gram1707_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1707_run8_eq : (box17503_10_gram1707_run0.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8)) = box17503_10_gram1707_run8 := by decide +kernel

private def box17503_10_gram1707_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1707_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3))).map Grid.toRows)
private def box17503_10_gram1707_run16 : Option (Grid 11) := box17503_10_gram1707_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1707_run16_eq : (box17503_10_gram1707_run8.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3)) = box17503_10_gram1707_run16 := by decide +kernel

private def box17503_10_gram1707_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1707_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a251))).map Grid.toRows)
private def box17503_10_gram1707_run24 : Option (Grid 11) := box17503_10_gram1707_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1707_run24_eq : (box17503_10_gram1707_run16.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a251)) = box17503_10_gram1707_run24 := by decide +kernel

private def box17503_10_gram1707_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1707_run24.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a941918091302130))).map Grid.toRows)
private def box17503_10_gram1707_run32 : Option (Grid 11) := box17503_10_gram1707_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1707_run32_eq : (box17503_10_gram1707_run24.bind (run row17503Orientation.signs 8 0x312032a993a8219882a5829591a4a251a941918091302130)) = box17503_10_gram1707_run32 := by decide +kernel

private def box17503_10_gram1707_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1707_run32.bind (run row17503Orientation.signs 4 0x312032a993a82198))).map Grid.toRows)
private def box17503_10_gram1707_run40 : Option (Grid 11) := box17503_10_gram1707_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1707_run40_eq : (box17503_10_gram1707_run32.bind (run row17503Orientation.signs 4 0x312032a993a82198)) = box17503_10_gram1707_run40 := by decide +kernel

private theorem box17503_10_gram1707_run : box17503_10_gram1705_right.bind (run row17503Orientation.signs 44 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a1a3814381a08150818031) = box17503_10_gram1707_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a1a3814381a08150818031 box17503_10_gram1707_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8 box17503_10_gram1707_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3 box17503_10_gram1707_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a251 box17503_10_gram1707_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x312032a993a8219882a5829591a4a251a941918091302130 box17503_10_gram1707_run32_eq (box17503_10_gram1707_run40_eq)))))

def box17503_10_gram1707 : Tree 11 := .close 44 0x312032a993a8219882a5829591a4a251a94191809130213095a832a882a58295a293a9439052a25190312150321095a893a891a451a492a3a94354a14381a251215093a851a850a8a943954384a1a3814381a08150818031
private theorem box17503_10_gram1707_checked : box17503_10_gram1707.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1705_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1707_run (by decide +kernel)

def box17503_10_gram1705 : Tree 11 := .split 12 0xa251903193a884a554a151a454a1a94153a891a851a8a381 1 8 (162490318342379) box17503_10_gram1706 box17503_10_gram1707
private theorem box17503_10_gram1705_checked : box17503_10_gram1705.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1701_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1705_run box17503_10_gram1705_left_eq box17503_10_gram1705_right_eq box17503_10_gram1706_checked box17503_10_gram1707_checked

def box17503_10_gram1701 : Tree 11 := .split 11 0x51a484a591a454a19381a94191a851a851a484a1a031 8 10 (-61167687849078) box17503_10_gram1702 box17503_10_gram1705
private theorem box17503_10_gram1701_checked : box17503_10_gram1701.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1691_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1701_run box17503_10_gram1701_left_eq box17503_10_gram1701_right_eq box17503_10_gram1702_checked box17503_10_gram1705_checked

def box17503_10_gram1691 : Tree 11 := .split 1 0x8031 1 10 (161370278254329) box17503_10_gram1692 box17503_10_gram1701
theorem box17503_10_gram1691_checked : box17503_10_gram1691.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1690_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1691_run box17503_10_gram1691_left_eq box17503_10_gram1691_right_eq box17503_10_gram1692_checked box17503_10_gram1701_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
