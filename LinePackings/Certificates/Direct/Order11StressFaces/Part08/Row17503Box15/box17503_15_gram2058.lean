module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram2058_run : box17503_15_gram2057_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram2057_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram2057_left

private def box17503_15_gram2058_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2057_left 0 0 8 10 (-41473249224938) false).map Grid.toRows)
private def box17503_15_gram2058_left : Option (Grid 11) := box17503_15_gram2058_leftRows.map Grid.ofRows
private theorem box17503_15_gram2058_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2057_left 0 0 8 10 (-41473249224938) false = box17503_15_gram2058_left := by decide +kernel

private def box17503_15_gram2058_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2057_left 0 0 8 10 (-41473249224938) true).map Grid.toRows)
private def box17503_15_gram2058_right : Option (Grid 11) := box17503_15_gram2058_rightRows.map Grid.ofRows
private theorem box17503_15_gram2058_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2057_left 0 0 8 10 (-41473249224938) true = box17503_15_gram2058_right := by decide +kernel

private def box17503_15_gram2059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2058_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_15_gram2059_run0 : Option (Grid 11) := box17503_15_gram2059_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2059_run0_eq : (box17503_15_gram2058_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_15_gram2059_run0 := by decide +kernel

private theorem box17503_15_gram2059_run : box17503_15_gram2058_left.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_15_gram2059_run0 :=
  box17503_15_gram2059_run0_eq

private def box17503_15_gram2059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2059_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2059_left : Option (Grid 11) := box17503_15_gram2059_leftRows.map Grid.ofRows
private theorem box17503_15_gram2059_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2059_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2059_left := by decide +kernel

private def box17503_15_gram2059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2059_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2059_right : Option (Grid 11) := box17503_15_gram2059_rightRows.map Grid.ofRows
private theorem box17503_15_gram2059_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2059_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2059_right := by decide +kernel

private def box17503_15_gram2060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2059_left.bind (run row17503Orientation.signs 8 0x9381904170a89184918387a184a19381a08140818031))).map Grid.toRows)
private def box17503_15_gram2060_run0 : Option (Grid 11) := box17503_15_gram2060_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2060_run0_eq : (box17503_15_gram2059_left.bind (run row17503Orientation.signs 8 0x9381904170a89184918387a184a19381a08140818031)) = box17503_15_gram2060_run0 := by decide +kernel

private def box17503_15_gram2060_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2060_run0.bind (run row17503Orientation.signs 3 0x9381904170a8))).map Grid.toRows)
private def box17503_15_gram2060_run8 : Option (Grid 11) := box17503_15_gram2060_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2060_run8_eq : (box17503_15_gram2060_run0.bind (run row17503Orientation.signs 3 0x9381904170a8)) = box17503_15_gram2060_run8 := by decide +kernel

private theorem box17503_15_gram2060_run : box17503_15_gram2059_left.bind (run row17503Orientation.signs 11 0x9381904170a89184918387a184a19381a08140818031) = box17503_15_gram2060_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9381904170a89184918387a184a19381a08140818031 box17503_15_gram2060_run0_eq (box17503_15_gram2060_run8_eq)

private def box17503_15_gram2060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2060_run8 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram2060_left : Option (Grid 11) := box17503_15_gram2060_leftRows.map Grid.ofRows
private theorem box17503_15_gram2060_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2060_run8 0 0 1 10 (109005771662428) false = box17503_15_gram2060_left := by decide +kernel

private def box17503_15_gram2060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2060_run8 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram2060_right : Option (Grid 11) := box17503_15_gram2060_rightRows.map Grid.ofRows
private theorem box17503_15_gram2060_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2060_run8 0 0 1 10 (109005771662428) true = box17503_15_gram2060_right := by decide +kernel

private def box17503_15_gram2061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2060_left.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a8918484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2061_run0 : Option (Grid 11) := box17503_15_gram2061_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run0_eq : (box17503_15_gram2060_left.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a8918484a140a1a381a081)) = box17503_15_gram2061_run0 := by decide +kernel

private def box17503_15_gram2061_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a251))).map Grid.toRows)
private def box17503_15_gram2061_run8 : Option (Grid 11) := box17503_15_gram2061_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run8_eq : (box17503_15_gram2061_run0.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a251)) = box17503_15_gram2061_run8 := by decide +kernel

private def box17503_15_gram2061_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285))).map Grid.toRows)
private def box17503_15_gram2061_run16 : Option (Grid 11) := box17503_15_gram2061_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run16_eq : (box17503_15_gram2061_run8.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285)) = box17503_15_gram2061_run16 := by decide +kernel

private def box17503_15_gram2061_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8))).map Grid.toRows)
private def box17503_15_gram2061_run24 : Option (Grid 11) := box17503_15_gram2061_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run24_eq : (box17503_15_gram2061_run16.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8)) = box17503_15_gram2061_run24 := by decide +kernel

private def box17503_15_gram2061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a285))).map Grid.toRows)
private def box17503_15_gram2061_run32 : Option (Grid 11) := box17503_15_gram2061_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run32_eq : (box17503_15_gram2061_run24.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a285)) = box17503_15_gram2061_run32 := by decide +kernel

private def box17503_15_gram2061_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run32.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285))).map Grid.toRows)
private def box17503_15_gram2061_run40 : Option (Grid 11) := box17503_15_gram2061_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run40_eq : (box17503_15_gram2061_run32.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285)) = box17503_15_gram2061_run40 := by decide +kernel

private def box17503_15_gram2061_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run40.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0))).map Grid.toRows)
private def box17503_15_gram2061_run48 : Option (Grid 11) := box17503_15_gram2061_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run48_eq : (box17503_15_gram2061_run40.bind (run row17503Orientation.signs 8 0x21a77296a285928521a482944293924342a1972121a0)) = box17503_15_gram2061_run48 := by decide +kernel

private def box17503_15_gram2061_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2061_run48.bind (run row17503Orientation.signs 3 0x21a77296a285))).map Grid.toRows)
private def box17503_15_gram2061_run56 : Option (Grid 11) := box17503_15_gram2061_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2061_run56_eq : (box17503_15_gram2061_run48.bind (run row17503Orientation.signs 3 0x21a77296a285)) = box17503_15_gram2061_run56 := by decide +kernel

private theorem box17503_15_gram2061_run : box17503_15_gram2060_left.bind (run row17503Orientation.signs 59 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a8918484a140a1a381a081) = box17503_15_gram2061_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a8918484a140a1a381a081 box17503_15_gram2061_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a251 box17503_15_gram2061_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285 box17503_15_gram2061_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8 box17503_15_gram2061_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a285 box17503_15_gram2061_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285 box17503_15_gram2061_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x21a77296a285928521a482944293924342a1972121a0 box17503_15_gram2061_run48_eq (box17503_15_gram2061_run56_eq)))))))

def box17503_15_gram2061 : Tree 11 := .close 59 0x21a77296a285928521a482944293924342a1972121a0324021a993a8429872969276a2859285728582a0a28582a042a0a28582a0a28597a1a94182a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a193814381a25175a853a851a8918484a140a1a381a081
private theorem box17503_15_gram2061_checked : box17503_15_gram2061.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2060_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2061_run (by decide +kernel)

private def box17503_15_gram2062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2060_right.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a25153a851a89184908484a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2062_run0 : Option (Grid 11) := box17503_15_gram2062_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run0_eq : (box17503_15_gram2060_right.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a25153a851a89184908484a140a1a381a081)) = box17503_15_gram2062_run0 := by decide +kernel

private def box17503_15_gram2062_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run0.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a251))).map Grid.toRows)
private def box17503_15_gram2062_run8 : Option (Grid 11) := box17503_15_gram2062_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run8_eq : (box17503_15_gram2062_run0.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a251)) = box17503_15_gram2062_run8 := by decide +kernel

private def box17503_15_gram2062_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run8.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8))).map Grid.toRows)
private def box17503_15_gram2062_run16 : Option (Grid 11) := box17503_15_gram2062_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run16_eq : (box17503_15_gram2062_run8.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8)) = box17503_15_gram2062_run16 := by decide +kernel

private def box17503_15_gram2062_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run16.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a0))).map Grid.toRows)
private def box17503_15_gram2062_run24 : Option (Grid 11) := box17503_15_gram2062_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run24_eq : (box17503_15_gram2062_run16.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a0)) = box17503_15_gram2062_run24 := by decide +kernel

private def box17503_15_gram2062_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run24.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a28591839543))).map Grid.toRows)
private def box17503_15_gram2062_run32 : Option (Grid 11) := box17503_15_gram2062_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run32_eq : (box17503_15_gram2062_run24.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a28591839543)) = box17503_15_gram2062_run32 := by decide +kernel

private def box17503_15_gram2062_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run32.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a2859285))).map Grid.toRows)
private def box17503_15_gram2062_run40 : Option (Grid 11) := box17503_15_gram2062_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run40_eq : (box17503_15_gram2062_run32.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a2859285)) = box17503_15_gram2062_run40 := by decide +kernel

private def box17503_15_gram2062_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run40.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072))).map Grid.toRows)
private def box17503_15_gram2062_run48 : Option (Grid 11) := box17503_15_gram2062_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run48_eq : (box17503_15_gram2062_run40.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072)) = box17503_15_gram2062_run48 := by decide +kernel

private def box17503_15_gram2062_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run48.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a2859285607290627251))).map Grid.toRows)
private def box17503_15_gram2062_run56 : Option (Grid 11) := box17503_15_gram2062_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run56_eq : (box17503_15_gram2062_run48.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a2859285607290627251)) = box17503_15_gram2062_run56 := by decide +kernel

private def box17503_15_gram2062_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run56.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980))).map Grid.toRows)
private def box17503_15_gram2062_run64 : Option (Grid 11) := box17503_15_gram2062_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run64_eq : (box17503_15_gram2062_run56.bind (run row17503Orientation.signs 8 0x95a84098219772969276a28592859762906297a1725182a021a0a980)) = box17503_15_gram2062_run64 := by decide +kernel

private def box17503_15_gram2062_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_run64.bind (run row17503Orientation.signs 6 0x95a84098219772969276a285))).map Grid.toRows)
private def box17503_15_gram2062_run72 : Option (Grid 11) := box17503_15_gram2062_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2062_run72_eq : (box17503_15_gram2062_run64.bind (run row17503Orientation.signs 6 0x95a84098219772969276a285)) = box17503_15_gram2062_run72 := by decide +kernel

private theorem box17503_15_gram2062_run : box17503_15_gram2060_right.bind (run row17503Orientation.signs 78 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a25153a851a89184908484a140a1a381a081) = box17503_15_gram2062_run72 :=
  run_from_eq row17503Orientation.signs 8 70 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a25153a851a89184908484a140a1a381a081 box17503_15_gram2062_run0_eq (run_from_eq row17503Orientation.signs 8 62 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a251 box17503_15_gram2062_run8_eq (run_from_eq row17503Orientation.signs 8 54 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8 box17503_15_gram2062_run16_eq (run_from_eq row17503Orientation.signs 8 46 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a0 box17503_15_gram2062_run24_eq (run_from_eq row17503Orientation.signs 8 38 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a28591839543 box17503_15_gram2062_run32_eq (run_from_eq row17503Orientation.signs 8 30 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a2859285 box17503_15_gram2062_run40_eq (run_from_eq row17503Orientation.signs 8 22 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072 box17503_15_gram2062_run48_eq (run_from_eq row17503Orientation.signs 8 14 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a2859285607290627251 box17503_15_gram2062_run56_eq (run_from_eq row17503Orientation.signs 8 6 0x95a84098219772969276a28592859762906297a1725182a021a0a980 box17503_15_gram2062_run64_eq (box17503_15_gram2062_run72_eq)))))))))

private def box17503_15_gram2062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2062_run72 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2062_left : Option (Grid 11) := box17503_15_gram2062_leftRows.map Grid.ofRows
private theorem box17503_15_gram2062_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2062_run72 0 0 8 10 (-47612569446528) false = box17503_15_gram2062_left := by decide +kernel

private def box17503_15_gram2062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2062_run72 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2062_right : Option (Grid 11) := box17503_15_gram2062_rightRows.map Grid.ofRows
private theorem box17503_15_gram2062_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2062_run72 0 0 8 10 (-47612569446528) true = box17503_15_gram2062_right := by decide +kernel

private def box17503_15_gram2063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a271a041a980a940))).map Grid.toRows)
private def box17503_15_gram2063_run0 : Option (Grid 11) := box17503_15_gram2063_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2063_run0_eq : (box17503_15_gram2062_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a271a041a980a940)) = box17503_15_gram2063_run0 := by decide +kernel

private theorem box17503_15_gram2063_run : box17503_15_gram2062_left.bind (run row17503Orientation.signs 8 0x905292a190a150a1a271a041a980a940) = box17503_15_gram2063_run0 :=
  box17503_15_gram2063_run0_eq

def box17503_15_gram2063 : Tree 11 := .close 8 0x905292a190a150a1a271a041a980a940
private theorem box17503_15_gram2063_checked : box17503_15_gram2063.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2062_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2063_run (by decide +kernel)

private def box17503_15_gram2064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2062_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a271a041a980a940))).map Grid.toRows)
private def box17503_15_gram2064_run0 : Option (Grid 11) := box17503_15_gram2064_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2064_run0_eq : (box17503_15_gram2062_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a271a041a980a940)) = box17503_15_gram2064_run0 := by decide +kernel

private theorem box17503_15_gram2064_run : box17503_15_gram2062_right.bind (run row17503Orientation.signs 8 0x905292a190a150a1a271a041a980a940) = box17503_15_gram2064_run0 :=
  box17503_15_gram2064_run0_eq

def box17503_15_gram2064 : Tree 11 := .close 8 0x905292a190a150a1a271a041a980a940
private theorem box17503_15_gram2064_checked : box17503_15_gram2064.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2062_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2064_run (by decide +kernel)

def box17503_15_gram2062 : Tree 11 := .split 78 0x95a84098219772969276a28592859762906297a1725182a021a0a980a94072969276a285928560729062725182a021a072969276a285928595436072725182a021a093a872969276a285928597a17251a94182a021a0a2859183954382a093a8a285a94182a0a285918382a093a8a285a94182a0a285918382a093a8a285a94182a0918375a154a14381a25153a851a89184908484a140a1a381a081 8 10 (-47612569446528) box17503_15_gram2063 box17503_15_gram2064
private theorem box17503_15_gram2062_checked : box17503_15_gram2062.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2060_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2062_run box17503_15_gram2062_left_eq box17503_15_gram2062_right_eq box17503_15_gram2063_checked box17503_15_gram2064_checked

def box17503_15_gram2060 : Tree 11 := .split 11 0x9381904170a89184918387a184a19381a08140818031 1 10 (109005771662428) box17503_15_gram2061 box17503_15_gram2062
private theorem box17503_15_gram2060_checked : box17503_15_gram2060.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2059_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2060_run box17503_15_gram2060_left_eq box17503_15_gram2060_right_eq box17503_15_gram2061_checked box17503_15_gram2062_checked

private def box17503_15_gram2065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2059_right.bind (run row17503Orientation.signs 8 0x4381903193849184918384a143818031))).map Grid.toRows)
private def box17503_15_gram2065_run0 : Option (Grid 11) := box17503_15_gram2065_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2065_run0_eq : (box17503_15_gram2059_right.bind (run row17503Orientation.signs 8 0x4381903193849184918384a143818031)) = box17503_15_gram2065_run0 := by decide +kernel

private theorem box17503_15_gram2065_run : box17503_15_gram2059_right.bind (run row17503Orientation.signs 8 0x4381903193849184918384a143818031) = box17503_15_gram2065_run0 :=
  box17503_15_gram2065_run0_eq

private def box17503_15_gram2065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2065_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram2065_left : Option (Grid 11) := box17503_15_gram2065_leftRows.map Grid.ofRows
private theorem box17503_15_gram2065_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2065_run0 0 0 1 10 (109005771662428) false = box17503_15_gram2065_left := by decide +kernel

private def box17503_15_gram2065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2065_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram2065_right : Option (Grid 11) := box17503_15_gram2065_rightRows.map Grid.ofRows
private theorem box17503_15_gram2065_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2065_run0 0 0 1 10 (109005771662428) true = box17503_15_gram2065_right := by decide +kernel

private def box17503_15_gram2066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2065_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a1a941918375a151a89384918487a184a1a381))).map Grid.toRows)
private def box17503_15_gram2066_run0 : Option (Grid 11) := box17503_15_gram2066_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2066_run0_eq : (box17503_15_gram2065_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a1a941918375a151a89384918487a184a1a381)) = box17503_15_gram2066_run0 := by decide +kernel

private def box17503_15_gram2066_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2066_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a1a941))).map Grid.toRows)
private def box17503_15_gram2066_run8 : Option (Grid 11) := box17503_15_gram2066_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2066_run8_eq : (box17503_15_gram2066_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a941918393a897a1a941)) = box17503_15_gram2066_run8 := by decide +kernel

private def box17503_15_gram2066_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2066_run8.bind (run row17503Orientation.signs 2 0x918393a8))).map Grid.toRows)
private def box17503_15_gram2066_run16 : Option (Grid 11) := box17503_15_gram2066_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2066_run16_eq : (box17503_15_gram2066_run8.bind (run row17503Orientation.signs 2 0x918393a8)) = box17503_15_gram2066_run16 := by decide +kernel

private theorem box17503_15_gram2066_run : box17503_15_gram2065_left.bind (run row17503Orientation.signs 18 0x918393a8a941918393a8a941918393a897a1a941918375a151a89384918487a184a1a381) = box17503_15_gram2066_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x918393a8a941918393a8a941918393a897a1a941918375a151a89384918487a184a1a381 box17503_15_gram2066_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x918393a8a941918393a8a941918393a897a1a941 box17503_15_gram2066_run8_eq (box17503_15_gram2066_run16_eq))

private def box17503_15_gram2066_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2066_run16 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2066_left : Option (Grid 11) := box17503_15_gram2066_leftRows.map Grid.ofRows
private theorem box17503_15_gram2066_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2066_run16 0 0 8 10 (-47612569446528) false = box17503_15_gram2066_left := by decide +kernel

private def box17503_15_gram2066_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2066_run16 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2066_right : Option (Grid 11) := box17503_15_gram2066_rightRows.map Grid.ofRows
private theorem box17503_15_gram2066_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2066_run16 0 0 8 10 (-47612569446528) true = box17503_15_gram2066_right := by decide +kernel

private def box17503_15_gram2067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2066_left.bind (run row17503Orientation.signs 8 0x90844093905295a89276954354a192a14381a2517251a941215097a853a851a890a850a8918484a140a1a081a941))).map Grid.toRows)
private def box17503_15_gram2067_run0 : Option (Grid 11) := box17503_15_gram2067_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2067_run0_eq : (box17503_15_gram2066_left.bind (run row17503Orientation.signs 8 0x90844093905295a89276954354a192a14381a2517251a941215097a853a851a890a850a8918484a140a1a081a941)) = box17503_15_gram2067_run0 := by decide +kernel

private def box17503_15_gram2067_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2067_run0.bind (run row17503Orientation.signs 8 0x90844093905295a89276954354a192a14381a2517251a941215097a853a8))).map Grid.toRows)
private def box17503_15_gram2067_run8 : Option (Grid 11) := box17503_15_gram2067_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2067_run8_eq : (box17503_15_gram2067_run0.bind (run row17503Orientation.signs 8 0x90844093905295a89276954354a192a14381a2517251a941215097a853a8)) = box17503_15_gram2067_run8 := by decide +kernel

private def box17503_15_gram2067_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2067_run8.bind (run row17503Orientation.signs 7 0x90844093905295a89276954354a1))).map Grid.toRows)
private def box17503_15_gram2067_run16 : Option (Grid 11) := box17503_15_gram2067_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2067_run16_eq : (box17503_15_gram2067_run8.bind (run row17503Orientation.signs 7 0x90844093905295a89276954354a1)) = box17503_15_gram2067_run16 := by decide +kernel

private theorem box17503_15_gram2067_run : box17503_15_gram2066_left.bind (run row17503Orientation.signs 23 0x90844093905295a89276954354a192a14381a2517251a941215097a853a851a890a850a8918484a140a1a081a941) = box17503_15_gram2067_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x90844093905295a89276954354a192a14381a2517251a941215097a853a851a890a850a8918484a140a1a081a941 box17503_15_gram2067_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x90844093905295a89276954354a192a14381a2517251a941215097a853a8 box17503_15_gram2067_run8_eq (box17503_15_gram2067_run16_eq))

def box17503_15_gram2067 : Tree 11 := .close 23 0x90844093905295a89276954354a192a14381a2517251a941215097a853a851a890a850a8918484a140a1a081a941
private theorem box17503_15_gram2067_checked : box17503_15_gram2067.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2066_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2067_run (by decide +kernel)

private def box17503_15_gram2068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2066_right.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a2517251a941215097a853a851a850a89184908487a184a140a1a081))).map Grid.toRows)
private def box17503_15_gram2068_run0 : Option (Grid 11) := box17503_15_gram2068_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2068_run0_eq : (box17503_15_gram2066_right.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a2517251a941215097a853a851a850a89184908487a184a140a1a081)) = box17503_15_gram2068_run0 := by decide +kernel

private def box17503_15_gram2068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2068_run0.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a2517251a941215097a853a8))).map Grid.toRows)
private def box17503_15_gram2068_run8 : Option (Grid 11) := box17503_15_gram2068_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2068_run8_eq : (box17503_15_gram2068_run0.bind (run row17503Orientation.signs 8 0x905295a89276954354a192a1a2517251a941215097a853a8)) = box17503_15_gram2068_run8 := by decide +kernel

private def box17503_15_gram2068_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2068_run8.bind (run row17503Orientation.signs 4 0x905295a892769543))).map Grid.toRows)
private def box17503_15_gram2068_run16 : Option (Grid 11) := box17503_15_gram2068_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2068_run16_eq : (box17503_15_gram2068_run8.bind (run row17503Orientation.signs 4 0x905295a892769543)) = box17503_15_gram2068_run16 := by decide +kernel

private theorem box17503_15_gram2068_run : box17503_15_gram2066_right.bind (run row17503Orientation.signs 20 0x905295a89276954354a192a1a2517251a941215097a853a851a850a89184908487a184a140a1a081) = box17503_15_gram2068_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x905295a89276954354a192a1a2517251a941215097a853a851a850a89184908487a184a140a1a081 box17503_15_gram2068_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x905295a89276954354a192a1a2517251a941215097a853a8 box17503_15_gram2068_run8_eq (box17503_15_gram2068_run16_eq))

def box17503_15_gram2068 : Tree 11 := .close 20 0x905295a89276954354a192a1a2517251a941215097a853a851a850a89184908487a184a140a1a081
private theorem box17503_15_gram2068_checked : box17503_15_gram2068.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2066_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2068_run (by decide +kernel)

def box17503_15_gram2066 : Tree 11 := .split 18 0x918393a8a941918393a8a941918393a897a1a941918375a151a89384918487a184a1a381 8 10 (-47612569446528) box17503_15_gram2067 box17503_15_gram2068
private theorem box17503_15_gram2066_checked : box17503_15_gram2066.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2065_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2066_run box17503_15_gram2066_left_eq box17503_15_gram2066_right_eq box17503_15_gram2067_checked box17503_15_gram2068_checked

private def box17503_15_gram2069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2065_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a175a154a14381a94153a891a851a89384918484a1a381))).map Grid.toRows)
private def box17503_15_gram2069_run0 : Option (Grid 11) := box17503_15_gram2069_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2069_run0_eq : (box17503_15_gram2065_right.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a175a154a14381a94153a891a851a89384918484a1a381)) = box17503_15_gram2069_run0 := by decide +kernel

private def box17503_15_gram2069_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2069_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a175a154a14381))).map Grid.toRows)
private def box17503_15_gram2069_run8 : Option (Grid 11) := box17503_15_gram2069_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2069_run8_eq : (box17503_15_gram2069_run0.bind (run row17503Orientation.signs 8 0x918393a8a941918393a897a175a154a14381)) = box17503_15_gram2069_run8 := by decide +kernel

private def box17503_15_gram2069_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2069_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_15_gram2069_run16 : Option (Grid 11) := box17503_15_gram2069_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2069_run16_eq : (box17503_15_gram2069_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_15_gram2069_run16 := by decide +kernel

private theorem box17503_15_gram2069_run : box17503_15_gram2065_right.bind (run row17503Orientation.signs 17 0x918393a8a941918393a897a175a154a14381a94153a891a851a89384918484a1a381) = box17503_15_gram2069_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x918393a8a941918393a897a175a154a14381a94153a891a851a89384918484a1a381 box17503_15_gram2069_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x918393a8a941918393a897a175a154a14381 box17503_15_gram2069_run8_eq (box17503_15_gram2069_run16_eq))

private def box17503_15_gram2069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2069_run16 0 0 8 10 (-47612569446528) false).map Grid.toRows)
private def box17503_15_gram2069_left : Option (Grid 11) := box17503_15_gram2069_leftRows.map Grid.ofRows
private theorem box17503_15_gram2069_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2069_run16 0 0 8 10 (-47612569446528) false = box17503_15_gram2069_left := by decide +kernel

private def box17503_15_gram2069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2069_run16 0 0 8 10 (-47612569446528) true).map Grid.toRows)
private def box17503_15_gram2069_right : Option (Grid 11) := box17503_15_gram2069_rightRows.map Grid.ofRows
private theorem box17503_15_gram2069_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2069_run16 0 0 8 10 (-47612569446528) true = box17503_15_gram2069_right := by decide +kernel

private def box17503_15_gram2070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2069_left.bind (run row17503Orientation.signs 8 0x80944093905295a8927692a17251a94121a0918375a1a251215097a893a851a890a850a8954340a1a081a941))).map Grid.toRows)
private def box17503_15_gram2070_run0 : Option (Grid 11) := box17503_15_gram2070_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2070_run0_eq : (box17503_15_gram2069_left.bind (run row17503Orientation.signs 8 0x80944093905295a8927692a17251a94121a0918375a1a251215097a893a851a890a850a8954340a1a081a941)) = box17503_15_gram2070_run0 := by decide +kernel

private def box17503_15_gram2070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2070_run0.bind (run row17503Orientation.signs 8 0x80944093905295a8927692a17251a94121a0918375a1a251215097a8))).map Grid.toRows)
private def box17503_15_gram2070_run8 : Option (Grid 11) := box17503_15_gram2070_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2070_run8_eq : (box17503_15_gram2070_run0.bind (run row17503Orientation.signs 8 0x80944093905295a8927692a17251a94121a0918375a1a251215097a8)) = box17503_15_gram2070_run8 := by decide +kernel

private def box17503_15_gram2070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2070_run8.bind (run row17503Orientation.signs 6 0x80944093905295a8927692a1))).map Grid.toRows)
private def box17503_15_gram2070_run16 : Option (Grid 11) := box17503_15_gram2070_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2070_run16_eq : (box17503_15_gram2070_run8.bind (run row17503Orientation.signs 6 0x80944093905295a8927692a1)) = box17503_15_gram2070_run16 := by decide +kernel

private theorem box17503_15_gram2070_run : box17503_15_gram2069_left.bind (run row17503Orientation.signs 22 0x80944093905295a8927692a17251a94121a0918375a1a251215097a893a851a890a850a8954340a1a081a941) = box17503_15_gram2070_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x80944093905295a8927692a17251a94121a0918375a1a251215097a893a851a890a850a8954340a1a081a941 box17503_15_gram2070_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093905295a8927692a17251a94121a0918375a1a251215097a8 box17503_15_gram2070_run8_eq (box17503_15_gram2070_run16_eq))

def box17503_15_gram2070 : Tree 11 := .close 22 0x80944093905295a8927692a17251a94121a0918375a1a251215097a893a851a890a850a8954340a1a081a941
private theorem box17503_15_gram2070_checked : box17503_15_gram2070.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2069_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2070_run (by decide +kernel)

private def box17503_15_gram2071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2069_right.bind (run row17503Orientation.signs 8 0x843043104098905295a892767251a9419231215097a851a850a89184954387a184a140a1a081a941))).map Grid.toRows)
private def box17503_15_gram2071_run0 : Option (Grid 11) := box17503_15_gram2071_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2071_run0_eq : (box17503_15_gram2069_right.bind (run row17503Orientation.signs 8 0x843043104098905295a892767251a9419231215097a851a850a89184954387a184a140a1a081a941)) = box17503_15_gram2071_run0 := by decide +kernel

private def box17503_15_gram2071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2071_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a892767251a9419231215097a851a8))).map Grid.toRows)
private def box17503_15_gram2071_run8 : Option (Grid 11) := box17503_15_gram2071_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2071_run8_eq : (box17503_15_gram2071_run0.bind (run row17503Orientation.signs 8 0x843043104098905295a892767251a9419231215097a851a8)) = box17503_15_gram2071_run8 := by decide +kernel

private def box17503_15_gram2071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2071_run8.bind (run row17503Orientation.signs 4 0x8430431040989052))).map Grid.toRows)
private def box17503_15_gram2071_run16 : Option (Grid 11) := box17503_15_gram2071_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2071_run16_eq : (box17503_15_gram2071_run8.bind (run row17503Orientation.signs 4 0x8430431040989052)) = box17503_15_gram2071_run16 := by decide +kernel

private theorem box17503_15_gram2071_run : box17503_15_gram2069_right.bind (run row17503Orientation.signs 20 0x843043104098905295a892767251a9419231215097a851a850a89184954387a184a140a1a081a941) = box17503_15_gram2071_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x843043104098905295a892767251a9419231215097a851a850a89184954387a184a140a1a081a941 box17503_15_gram2071_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x843043104098905295a892767251a9419231215097a851a8 box17503_15_gram2071_run8_eq (box17503_15_gram2071_run16_eq))

def box17503_15_gram2071 : Tree 11 := .close 20 0x843043104098905295a892767251a9419231215097a851a850a89184954387a184a140a1a081a941
private theorem box17503_15_gram2071_checked : box17503_15_gram2071.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2069_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2071_run (by decide +kernel)

def box17503_15_gram2069 : Tree 11 := .split 17 0x918393a8a941918393a897a175a154a14381a94153a891a851a89384918484a1a381 8 10 (-47612569446528) box17503_15_gram2070 box17503_15_gram2071
private theorem box17503_15_gram2069_checked : box17503_15_gram2069.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2065_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2069_run box17503_15_gram2069_left_eq box17503_15_gram2069_right_eq box17503_15_gram2070_checked box17503_15_gram2071_checked

def box17503_15_gram2065 : Tree 11 := .split 8 0x4381903193849184918384a143818031 1 10 (109005771662428) box17503_15_gram2066 box17503_15_gram2069
private theorem box17503_15_gram2065_checked : box17503_15_gram2065.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2059_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2065_run box17503_15_gram2065_left_eq box17503_15_gram2065_right_eq box17503_15_gram2066_checked box17503_15_gram2069_checked

def box17503_15_gram2059 : Tree 11 := .split 4 0x87a187a575a151a8 1 8 (189161105121101) box17503_15_gram2060 box17503_15_gram2065
private theorem box17503_15_gram2059_checked : box17503_15_gram2059.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2058_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2059_run box17503_15_gram2059_left_eq box17503_15_gram2059_right_eq box17503_15_gram2060_checked box17503_15_gram2065_checked

private def box17503_15_gram2072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2058_right.bind (run row17503Orientation.signs 4 0x87a187a575a151a8))).map Grid.toRows)
private def box17503_15_gram2072_run0 : Option (Grid 11) := box17503_15_gram2072_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2072_run0_eq : (box17503_15_gram2058_right.bind (run row17503Orientation.signs 4 0x87a187a575a151a8)) = box17503_15_gram2072_run0 := by decide +kernel

private theorem box17503_15_gram2072_run : box17503_15_gram2058_right.bind (run row17503Orientation.signs 4 0x87a187a575a151a8) = box17503_15_gram2072_run0 :=
  box17503_15_gram2072_run0_eq

private def box17503_15_gram2072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2072_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram2072_left : Option (Grid 11) := box17503_15_gram2072_leftRows.map Grid.ofRows
private theorem box17503_15_gram2072_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2072_run0 0 0 1 8 (189161105121101) false = box17503_15_gram2072_left := by decide +kernel

private def box17503_15_gram2072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2072_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram2072_right : Option (Grid 11) := box17503_15_gram2072_rightRows.map Grid.ofRows
private theorem box17503_15_gram2072_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2072_run0 0 0 1 8 (189161105121101) true = box17503_15_gram2072_right := by decide +kernel

private def box17503_15_gram2073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2072_left.bind (run row17503Orientation.signs 8 0x918393819184918387a184a193818031))).map Grid.toRows)
private def box17503_15_gram2073_run0 : Option (Grid 11) := box17503_15_gram2073_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2073_run0_eq : (box17503_15_gram2072_left.bind (run row17503Orientation.signs 8 0x918393819184918387a184a193818031)) = box17503_15_gram2073_run0 := by decide +kernel

private theorem box17503_15_gram2073_run : box17503_15_gram2072_left.bind (run row17503Orientation.signs 8 0x918393819184918387a184a193818031) = box17503_15_gram2073_run0 :=
  box17503_15_gram2073_run0_eq

private def box17503_15_gram2073_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2073_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram2073_left : Option (Grid 11) := box17503_15_gram2073_leftRows.map Grid.ofRows
private theorem box17503_15_gram2073_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2073_run0 0 0 1 10 (109005771662428) false = box17503_15_gram2073_left := by decide +kernel

private def box17503_15_gram2073_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2073_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram2073_right : Option (Grid 11) := box17503_15_gram2073_rightRows.map Grid.ofRows
private theorem box17503_15_gram2073_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2073_run0 0 0 1 10 (109005771662428) true = box17503_15_gram2073_right := by decide +kernel

private def box17503_15_gram2074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2073_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a0874381a94170a8918487a184a19781a381a081))).map Grid.toRows)
private def box17503_15_gram2074_run0 : Option (Grid 11) := box17503_15_gram2074_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2074_run0_eq : (box17503_15_gram2073_left.bind (run row17503Orientation.signs 8 0x918393a8a941918393a8a0874381a94170a8918487a184a19781a381a081)) = box17503_15_gram2074_run0 := by decide +kernel

private def box17503_15_gram2074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2074_run0.bind (run row17503Orientation.signs 7 0x918393a8a941918393a8a0874381))).map Grid.toRows)
private def box17503_15_gram2074_run8 : Option (Grid 11) := box17503_15_gram2074_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2074_run8_eq : (box17503_15_gram2074_run0.bind (run row17503Orientation.signs 7 0x918393a8a941918393a8a0874381)) = box17503_15_gram2074_run8 := by decide +kernel

private theorem box17503_15_gram2074_run : box17503_15_gram2073_left.bind (run row17503Orientation.signs 15 0x918393a8a941918393a8a0874381a94170a8918487a184a19781a381a081) = box17503_15_gram2074_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x918393a8a941918393a8a0874381a94170a8918487a184a19781a381a081 box17503_15_gram2074_run0_eq (box17503_15_gram2074_run8_eq)

private def box17503_15_gram2074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2074_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2074_left : Option (Grid 11) := box17503_15_gram2074_leftRows.map Grid.ofRows
private theorem box17503_15_gram2074_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2074_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2074_left := by decide +kernel

private def box17503_15_gram2074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2074_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2074_right : Option (Grid 11) := box17503_15_gram2074_rightRows.map Grid.ofRows
private theorem box17503_15_gram2074_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2074_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2074_right := by decide +kernel

private def box17503_15_gram2075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2074_left.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a851a850a8918484a1a941))).map Grid.toRows)
private def box17503_15_gram2075_run0 : Option (Grid 11) := box17503_15_gram2075_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2075_run0_eq : (box17503_15_gram2074_left.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a851a850a8918484a1a941)) = box17503_15_gram2075_run0 := by decide +kernel

private def box17503_15_gram2075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2075_run0.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a2517251215097a8))).map Grid.toRows)
private def box17503_15_gram2075_run8 : Option (Grid 11) := box17503_15_gram2075_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2075_run8_eq : (box17503_15_gram2075_run0.bind (run row17503Orientation.signs 8 0x925195212130321021a99276954354a192a1a2517251215097a8)) = box17503_15_gram2075_run8 := by decide +kernel

private def box17503_15_gram2075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2075_run8.bind (run row17503Orientation.signs 5 0x925195212130321021a9))).map Grid.toRows)
private def box17503_15_gram2075_run16 : Option (Grid 11) := box17503_15_gram2075_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2075_run16_eq : (box17503_15_gram2075_run8.bind (run row17503Orientation.signs 5 0x925195212130321021a9)) = box17503_15_gram2075_run16 := by decide +kernel

private theorem box17503_15_gram2075_run : box17503_15_gram2074_left.bind (run row17503Orientation.signs 21 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a851a850a8918484a1a941) = box17503_15_gram2075_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a851a850a8918484a1a941 box17503_15_gram2075_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x925195212130321021a99276954354a192a1a2517251215097a8 box17503_15_gram2075_run8_eq (box17503_15_gram2075_run16_eq))

def box17503_15_gram2075 : Tree 11 := .close 21 0x925195212130321021a99276954354a192a1a2517251215097a895a875a853a851a850a8918484a1a941
private theorem box17503_15_gram2075_checked : box17503_15_gram2075.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2074_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2075_run (by decide +kernel)

private def box17503_15_gram2076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2074_right.bind (run row17503Orientation.signs 8 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941))).map Grid.toRows)
private def box17503_15_gram2076_run0 : Option (Grid 11) := box17503_15_gram2076_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2076_run0_eq : (box17503_15_gram2074_right.bind (run row17503Orientation.signs 8 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941)) = box17503_15_gram2076_run0 := by decide +kernel

private def box17503_15_gram2076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2076_run0.bind (run row17503Orientation.signs 8 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a8))).map Grid.toRows)
private def box17503_15_gram2076_run8 : Option (Grid 11) := box17503_15_gram2076_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2076_run8_eq : (box17503_15_gram2076_run0.bind (run row17503Orientation.signs 8 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a8)) = box17503_15_gram2076_run8 := by decide +kernel

private def box17503_15_gram2076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2076_run8.bind (run row17503Orientation.signs 8 0x94323291425193212130321021a94298a2877296927682a5))).map Grid.toRows)
private def box17503_15_gram2076_run16 : Option (Grid 11) := box17503_15_gram2076_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2076_run16_eq : (box17503_15_gram2076_run8.bind (run row17503Orientation.signs 8 0x94323291425193212130321021a94298a2877296927682a5)) = box17503_15_gram2076_run16 := by decide +kernel

private def box17503_15_gram2076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2076_run16.bind (run row17503Orientation.signs 4 0x9432329142519321))).map Grid.toRows)
private def box17503_15_gram2076_run24 : Option (Grid 11) := box17503_15_gram2076_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2076_run24_eq : (box17503_15_gram2076_run16.bind (run row17503Orientation.signs 4 0x9432329142519321)) = box17503_15_gram2076_run24 := by decide +kernel

private theorem box17503_15_gram2076_run : box17503_15_gram2074_right.bind (run row17503Orientation.signs 28 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941) = box17503_15_gram2076_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941 box17503_15_gram2076_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a8 box17503_15_gram2076_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x94323291425193212130321021a94298a2877296927682a5 box17503_15_gram2076_run16_eq (box17503_15_gram2076_run24_eq)))

def box17503_15_gram2076 : Tree 11 := .close 28 0x94323291425193212130321021a94298a2877296927682a554a192a1a2517251a941215097a875a851a850a8a087918487a184a1a081a941
private theorem box17503_15_gram2076_checked : box17503_15_gram2076.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2074_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2076_run (by decide +kernel)

def box17503_15_gram2074 : Tree 11 := .split 15 0x918393a8a941918393a8a0874381a94170a8918487a184a19781a381a081 8 10 (-35333929003348) box17503_15_gram2075 box17503_15_gram2076
private theorem box17503_15_gram2074_checked : box17503_15_gram2074.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2073_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2074_run box17503_15_gram2074_left_eq box17503_15_gram2074_right_eq box17503_15_gram2075_checked box17503_15_gram2076_checked

private def box17503_15_gram2077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2073_right.bind (run row17503Orientation.signs 8 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381903193a853a851a8918484a1a381a941))).map Grid.toRows)
private def box17503_15_gram2077_run0 : Option (Grid 11) := box17503_15_gram2077_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2077_run0_eq : (box17503_15_gram2073_right.bind (run row17503Orientation.signs 8 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381903193a853a851a8918484a1a381a941)) = box17503_15_gram2077_run0 := by decide +kernel

private def box17503_15_gram2077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2077_run0.bind (run row17503Orientation.signs 8 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381))).map Grid.toRows)
private def box17503_15_gram2077_run8 : Option (Grid 11) := box17503_15_gram2077_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2077_run8_eq : (box17503_15_gram2077_run0.bind (run row17503Orientation.signs 8 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381)) = box17503_15_gram2077_run8 := by decide +kernel

private def box17503_15_gram2077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2077_run8.bind (run row17503Orientation.signs 8 0x9183213093a832544251a94121303254918393a84251))).map Grid.toRows)
private def box17503_15_gram2077_run16 : Option (Grid 11) := box17503_15_gram2077_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2077_run16_eq : (box17503_15_gram2077_run8.bind (run row17503Orientation.signs 8 0x9183213093a832544251a94121303254918393a84251)) = box17503_15_gram2077_run16 := by decide +kernel

private def box17503_15_gram2077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2077_run16.bind (run row17503Orientation.signs 3 0x9183213093a8))).map Grid.toRows)
private def box17503_15_gram2077_run24 : Option (Grid 11) := box17503_15_gram2077_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2077_run24_eq : (box17503_15_gram2077_run16.bind (run row17503Orientation.signs 3 0x9183213093a8)) = box17503_15_gram2077_run24 := by decide +kernel

private theorem box17503_15_gram2077_run : box17503_15_gram2073_right.bind (run row17503Orientation.signs 27 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381903193a853a851a8918484a1a381a941) = box17503_15_gram2077_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381903193a853a851a8918484a1a381a941 box17503_15_gram2077_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381 box17503_15_gram2077_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x9183213093a832544251a94121303254918393a84251 box17503_15_gram2077_run16_eq (box17503_15_gram2077_run24_eq)))

private def box17503_15_gram2077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2077_run24 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2077_left : Option (Grid 11) := box17503_15_gram2077_leftRows.map Grid.ofRows
private theorem box17503_15_gram2077_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2077_run24 0 0 8 10 (-35333929003348) false = box17503_15_gram2077_left := by decide +kernel

private def box17503_15_gram2077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2077_run24 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2077_right : Option (Grid 11) := box17503_15_gram2077_rightRows.map Grid.ofRows
private theorem box17503_15_gram2077_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2077_run24 0 0 8 10 (-35333929003348) true = box17503_15_gram2077_right := by decide +kernel

private def box17503_15_gram2078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2077_left.bind (run row17503Orientation.signs 8 0x809490529276954354a192a14381a2517251215097a895a875a893a853a851a850a884a140a1a381a081a941))).map Grid.toRows)
private def box17503_15_gram2078_run0 : Option (Grid 11) := box17503_15_gram2078_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2078_run0_eq : (box17503_15_gram2077_left.bind (run row17503Orientation.signs 8 0x809490529276954354a192a14381a2517251215097a895a875a893a853a851a850a884a140a1a381a081a941)) = box17503_15_gram2078_run0 := by decide +kernel

private def box17503_15_gram2078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2078_run0.bind (run row17503Orientation.signs 8 0x809490529276954354a192a14381a2517251215097a895a875a893a8))).map Grid.toRows)
private def box17503_15_gram2078_run8 : Option (Grid 11) := box17503_15_gram2078_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2078_run8_eq : (box17503_15_gram2078_run0.bind (run row17503Orientation.signs 8 0x809490529276954354a192a14381a2517251215097a895a875a893a8)) = box17503_15_gram2078_run8 := by decide +kernel

private def box17503_15_gram2078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2078_run8.bind (run row17503Orientation.signs 6 0x809490529276954354a192a1))).map Grid.toRows)
private def box17503_15_gram2078_run16 : Option (Grid 11) := box17503_15_gram2078_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2078_run16_eq : (box17503_15_gram2078_run8.bind (run row17503Orientation.signs 6 0x809490529276954354a192a1)) = box17503_15_gram2078_run16 := by decide +kernel

private theorem box17503_15_gram2078_run : box17503_15_gram2077_left.bind (run row17503Orientation.signs 22 0x809490529276954354a192a14381a2517251215097a895a875a893a853a851a850a884a140a1a381a081a941) = box17503_15_gram2078_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490529276954354a192a14381a2517251215097a895a875a893a853a851a850a884a140a1a381a081a941 box17503_15_gram2078_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490529276954354a192a14381a2517251215097a895a875a893a8 box17503_15_gram2078_run8_eq (box17503_15_gram2078_run16_eq))

def box17503_15_gram2078 : Tree 11 := .close 22 0x809490529276954354a192a14381a2517251215097a895a875a893a853a851a850a884a140a1a381a081a941
private theorem box17503_15_gram2078_checked : box17503_15_gram2078.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2077_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2078_run (by decide +kernel)

private def box17503_15_gram2079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2077_right.bind (run row17503Orientation.signs 8 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a851a870a84398918487a184a1a381a081))).map Grid.toRows)
private def box17503_15_gram2079_run0 : Option (Grid 11) := box17503_15_gram2079_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2079_run0_eq : (box17503_15_gram2077_right.bind (run row17503Orientation.signs 8 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a851a870a84398918487a184a1a381a081)) = box17503_15_gram2079_run0 := by decide +kernel

private def box17503_15_gram2079_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2079_run0.bind (run row17503Orientation.signs 8 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a8))).map Grid.toRows)
private def box17503_15_gram2079_run8 : Option (Grid 11) := box17503_15_gram2079_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2079_run8_eq : (box17503_15_gram2079_run0.bind (run row17503Orientation.signs 8 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a8)) = box17503_15_gram2079_run8 := by decide +kernel

private def box17503_15_gram2079_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2079_run8.bind (run row17503Orientation.signs 8 0x3041438040989052927695437251213097a893a850a8a087325475a154a1))).map Grid.toRows)
private def box17503_15_gram2079_run16 : Option (Grid 11) := box17503_15_gram2079_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2079_run16_eq : (box17503_15_gram2079_run8.bind (run row17503Orientation.signs 8 0x3041438040989052927695437251213097a893a850a8a087325475a154a1)) = box17503_15_gram2079_run16 := by decide +kernel

private def box17503_15_gram2079_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2079_run16.bind (run row17503Orientation.signs 7 0x3041438040989052927695437251))).map Grid.toRows)
private def box17503_15_gram2079_run24 : Option (Grid 11) := box17503_15_gram2079_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2079_run24_eq : (box17503_15_gram2079_run16.bind (run row17503Orientation.signs 7 0x3041438040989052927695437251)) = box17503_15_gram2079_run24 := by decide +kernel

private theorem box17503_15_gram2079_run : box17503_15_gram2077_right.bind (run row17503Orientation.signs 31 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a851a870a84398918487a184a1a381a081) = box17503_15_gram2079_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a851a870a84398918487a184a1a381a081 box17503_15_gram2079_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a8 box17503_15_gram2079_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x3041438040989052927695437251213097a893a850a8a087325475a154a1 box17503_15_gram2079_run16_eq (box17503_15_gram2079_run24_eq)))

def box17503_15_gram2079 : Tree 11 := .close 31 0x3041438040989052927695437251213097a893a850a8a087325475a154a192a140a1a2514251a94195a853a871a851a870a84398918487a184a1a381a081
private theorem box17503_15_gram2079_checked : box17503_15_gram2079.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2077_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2079_run (by decide +kernel)

def box17503_15_gram2077 : Tree 11 := .split 27 0x9183213093a832544251a94121303254918393a84251a941918393a8a941918354a197814381903193a853a851a8918484a1a381a941 8 10 (-35333929003348) box17503_15_gram2078 box17503_15_gram2079
private theorem box17503_15_gram2077_checked : box17503_15_gram2077.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2073_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2077_run box17503_15_gram2077_left_eq box17503_15_gram2077_right_eq box17503_15_gram2078_checked box17503_15_gram2079_checked

def box17503_15_gram2073 : Tree 11 := .split 8 0x918393819184918387a184a193818031 1 10 (109005771662428) box17503_15_gram2074 box17503_15_gram2077
private theorem box17503_15_gram2073_checked : box17503_15_gram2073.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2072_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2073_run box17503_15_gram2073_left_eq box17503_15_gram2073_right_eq box17503_15_gram2074_checked box17503_15_gram2077_checked

private def box17503_15_gram2080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2072_right.bind (run row17503Orientation.signs 8 0x93819183938190419184918384a18031))).map Grid.toRows)
private def box17503_15_gram2080_run0 : Option (Grid 11) := box17503_15_gram2080_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2080_run0_eq : (box17503_15_gram2072_right.bind (run row17503Orientation.signs 8 0x93819183938190419184918384a18031)) = box17503_15_gram2080_run0 := by decide +kernel

private theorem box17503_15_gram2080_run : box17503_15_gram2072_right.bind (run row17503Orientation.signs 8 0x93819183938190419184918384a18031) = box17503_15_gram2080_run0 :=
  box17503_15_gram2080_run0_eq

private def box17503_15_gram2080_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2080_run0 0 0 1 10 (109005771662428) false).map Grid.toRows)
private def box17503_15_gram2080_left : Option (Grid 11) := box17503_15_gram2080_leftRows.map Grid.ofRows
private theorem box17503_15_gram2080_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2080_run0 0 0 1 10 (109005771662428) false = box17503_15_gram2080_left := by decide +kernel

private def box17503_15_gram2080_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2080_run0 0 0 1 10 (109005771662428) true).map Grid.toRows)
private def box17503_15_gram2080_right : Option (Grid 11) := box17503_15_gram2080_rightRows.map Grid.ofRows
private theorem box17503_15_gram2080_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2080_run0 0 0 1 10 (109005771662428) true = box17503_15_gram2080_right := by decide +kernel

private def box17503_15_gram2081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2080_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a854a1438151a8918487a184a1a381a941))).map Grid.toRows)
private def box17503_15_gram2081_run0 : Option (Grid 11) := box17503_15_gram2081_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2081_run0_eq : (box17503_15_gram2080_left.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a854a1438151a8918487a184a1a381a941)) = box17503_15_gram2081_run0 := by decide +kernel

private def box17503_15_gram2081_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2081_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8))).map Grid.toRows)
private def box17503_15_gram2081_run8 : Option (Grid 11) := box17503_15_gram2081_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2081_run8_eq : (box17503_15_gram2081_run0.bind (run row17503Orientation.signs 8 0x93a8a941918393a8a941918393a8a941918393a8)) = box17503_15_gram2081_run8 := by decide +kernel

private def box17503_15_gram2081_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2081_run8.bind (run row17503Orientation.signs 2 0x93a8a941))).map Grid.toRows)
private def box17503_15_gram2081_run16 : Option (Grid 11) := box17503_15_gram2081_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2081_run16_eq : (box17503_15_gram2081_run8.bind (run row17503Orientation.signs 2 0x93a8a941)) = box17503_15_gram2081_run16 := by decide +kernel

private theorem box17503_15_gram2081_run : box17503_15_gram2080_left.bind (run row17503Orientation.signs 18 0x93a8a941918393a8a941918393a8a941918393a854a1438151a8918487a184a1a381a941) = box17503_15_gram2081_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a8a941918393a8a941918393a8a941918393a854a1438151a8918487a184a1a381a941 box17503_15_gram2081_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a8a941918393a8a941918393a8a941918393a8 box17503_15_gram2081_run8_eq (box17503_15_gram2081_run16_eq))

private def box17503_15_gram2081_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2081_run16 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2081_left : Option (Grid 11) := box17503_15_gram2081_leftRows.map Grid.ofRows
private theorem box17503_15_gram2081_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2081_run16 0 0 8 10 (-35333929003348) false = box17503_15_gram2081_left := by decide +kernel

private def box17503_15_gram2081_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2081_run16 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2081_right : Option (Grid 11) := box17503_15_gram2081_rightRows.map Grid.ofRows
private theorem box17503_15_gram2081_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2081_run16 0 0 8 10 (-35333929003348) true = box17503_15_gram2081_right := by decide +kernel

private def box17503_15_gram2082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2081_left.bind (run row17503Orientation.signs 8 0x409890529276954354a192a14381a2517251215097a895a875a853a851a850a884a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2082_run0 : Option (Grid 11) := box17503_15_gram2082_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2082_run0_eq : (box17503_15_gram2081_left.bind (run row17503Orientation.signs 8 0x409890529276954354a192a14381a2517251215097a895a875a853a851a850a884a140a1a381a081)) = box17503_15_gram2082_run0 := by decide +kernel

private def box17503_15_gram2082_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2082_run0.bind (run row17503Orientation.signs 8 0x409890529276954354a192a14381a2517251215097a895a8))).map Grid.toRows)
private def box17503_15_gram2082_run8 : Option (Grid 11) := box17503_15_gram2082_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2082_run8_eq : (box17503_15_gram2082_run0.bind (run row17503Orientation.signs 8 0x409890529276954354a192a14381a2517251215097a895a8)) = box17503_15_gram2082_run8 := by decide +kernel

private def box17503_15_gram2082_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2082_run8.bind (run row17503Orientation.signs 4 0x4098905292769543))).map Grid.toRows)
private def box17503_15_gram2082_run16 : Option (Grid 11) := box17503_15_gram2082_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2082_run16_eq : (box17503_15_gram2082_run8.bind (run row17503Orientation.signs 4 0x4098905292769543)) = box17503_15_gram2082_run16 := by decide +kernel

private theorem box17503_15_gram2082_run : box17503_15_gram2081_left.bind (run row17503Orientation.signs 20 0x409890529276954354a192a14381a2517251215097a895a875a853a851a850a884a140a1a381a081) = box17503_15_gram2082_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x409890529276954354a192a14381a2517251215097a895a875a853a851a850a884a140a1a381a081 box17503_15_gram2082_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x409890529276954354a192a14381a2517251215097a895a8 box17503_15_gram2082_run8_eq (box17503_15_gram2082_run16_eq))

def box17503_15_gram2082 : Tree 11 := .close 20 0x409890529276954354a192a14381a2517251215097a895a875a853a851a850a884a140a1a381a081
private theorem box17503_15_gram2082_checked : box17503_15_gram2082.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2081_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2082_run (by decide +kernel)

private def box17503_15_gram2083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2081_right.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a843989184918387a184a140a1a381a081))).map Grid.toRows)
private def box17503_15_gram2083_run0 : Option (Grid 11) := box17503_15_gram2083_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run0_eq : (box17503_15_gram2081_right.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a843989184918387a184a140a1a381a081)) = box17503_15_gram2083_run0 := by decide +kernel

private def box17503_15_gram2083_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run0.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a8))).map Grid.toRows)
private def box17503_15_gram2083_run8 : Option (Grid 11) := box17503_15_gram2083_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run8_eq : (box17503_15_gram2083_run0.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a8)) = box17503_15_gram2083_run8 := by decide +kernel

private def box17503_15_gram2083_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run8.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251))).map Grid.toRows)
private def box17503_15_gram2083_run16 : Option (Grid 11) := box17503_15_gram2083_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run16_eq : (box17503_15_gram2083_run8.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251)) = box17503_15_gram2083_run16 := by decide +kernel

private def box17503_15_gram2083_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run16.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240))).map Grid.toRows)
private def box17503_15_gram2083_run24 : Option (Grid 11) := box17503_15_gram2083_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run24_eq : (box17503_15_gram2083_run16.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240)) = box17503_15_gram2083_run24 := by decide +kernel

private def box17503_15_gram2083_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run24.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a9412130))).map Grid.toRows)
private def box17503_15_gram2083_run32 : Option (Grid 11) := box17503_15_gram2083_run32Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run32_eq : (box17503_15_gram2083_run24.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a9412130)) = box17503_15_gram2083_run32 := by decide +kernel

private def box17503_15_gram2083_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run32.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a87296))).map Grid.toRows)
private def box17503_15_gram2083_run40 : Option (Grid 11) := box17503_15_gram2083_run40Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run40_eq : (box17503_15_gram2083_run32.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a87296)) = box17503_15_gram2083_run40 := by decide +kernel

private def box17503_15_gram2083_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run40.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072))).map Grid.toRows)
private def box17503_15_gram2083_run48 : Option (Grid 11) := box17503_15_gram2083_run48Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run48_eq : (box17503_15_gram2083_run40.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072)) = box17503_15_gram2083_run48 := by decide +kernel

private def box17503_15_gram2083_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run48.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a980))).map Grid.toRows)
private def box17503_15_gram2083_run56 : Option (Grid 11) := box17503_15_gram2083_run56Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run56_eq : (box17503_15_gram2083_run48.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a980)) = box17503_15_gram2083_run56 := by decide +kernel

private def box17503_15_gram2083_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run56.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a041409872969276))).map Grid.toRows)
private def box17503_15_gram2083_run64 : Option (Grid 11) := box17503_15_gram2083_run64Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run64_eq : (box17503_15_gram2083_run56.bind (run row17503Orientation.signs 8 0xa8418490906292a140a1a271a941a041409872969276)) = box17503_15_gram2083_run64 := by decide +kernel

private def box17503_15_gram2083_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2083_run64.bind (run row17503Orientation.signs 3 0xa84184909062))).map Grid.toRows)
private def box17503_15_gram2083_run72 : Option (Grid 11) := box17503_15_gram2083_run72Rows.map Grid.ofRows
private theorem box17503_15_gram2083_run72_eq : (box17503_15_gram2083_run64.bind (run row17503Orientation.signs 3 0xa84184909062)) = box17503_15_gram2083_run72 := by decide +kernel

private theorem box17503_15_gram2083_run : box17503_15_gram2081_right.bind (run row17503Orientation.signs 75 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a843989184918387a184a140a1a381a081) = box17503_15_gram2083_run72 :=
  run_from_eq row17503Orientation.signs 8 67 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a843989184918387a184a140a1a381a081 box17503_15_gram2083_run0_eq (run_from_eq row17503Orientation.signs 8 59 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a8 box17503_15_gram2083_run8_eq (run_from_eq row17503Orientation.signs 8 51 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251 box17503_15_gram2083_run16_eq (run_from_eq row17503Orientation.signs 8 43 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240 box17503_15_gram2083_run24_eq (run_from_eq row17503Orientation.signs 8 35 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a9412130 box17503_15_gram2083_run32_eq (run_from_eq row17503Orientation.signs 8 27 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a87296 box17503_15_gram2083_run40_eq (run_from_eq row17503Orientation.signs 8 19 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072 box17503_15_gram2083_run48_eq (run_from_eq row17503Orientation.signs 8 11 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a980 box17503_15_gram2083_run56_eq (run_from_eq row17503Orientation.signs 8 3 0xa8418490906292a140a1a271a941a041409872969276 box17503_15_gram2083_run64_eq (box17503_15_gram2083_run72_eq)))))))))

def box17503_15_gram2083 : Tree 11 := .close 75 0xa8418490906292a140a1a271a941a04140987296927691a491836072906292a1a271a941a98097a893a891a890a87296927691836072906292a1a271a94197a893a891a8729692769183607292a1a2517251a941213097a893a87296918392434251a9413240213097a893a83254918375a154a14251a941215093a853a871a851a870a850a843989184918387a184a140a1a381a081
private theorem box17503_15_gram2083_checked : box17503_15_gram2083.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2081_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2083_run (by decide +kernel)

def box17503_15_gram2081 : Tree 11 := .split 18 0x93a8a941918393a8a941918393a8a941918393a854a1438151a8918487a184a1a381a941 8 10 (-35333929003348) box17503_15_gram2082 box17503_15_gram2083
private theorem box17503_15_gram2081_checked : box17503_15_gram2081.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2080_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2081_run box17503_15_gram2081_left_eq box17503_15_gram2081_right_eq box17503_15_gram2082_checked box17503_15_gram2083_checked

private def box17503_15_gram2084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2080_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89184918384a1a381a941))).map Grid.toRows)
private def box17503_15_gram2084_run0 : Option (Grid 11) := box17503_15_gram2084_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2084_run0_eq : (box17503_15_gram2080_right.bind (run row17503Orientation.signs 8 0x93a89183a94193a89183a94193a89184918384a1a381a941)) = box17503_15_gram2084_run0 := by decide +kernel

private def box17503_15_gram2084_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2084_run0.bind (run row17503Orientation.signs 4 0x93a89183a94193a8))).map Grid.toRows)
private def box17503_15_gram2084_run8 : Option (Grid 11) := box17503_15_gram2084_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2084_run8_eq : (box17503_15_gram2084_run0.bind (run row17503Orientation.signs 4 0x93a89183a94193a8)) = box17503_15_gram2084_run8 := by decide +kernel

private theorem box17503_15_gram2084_run : box17503_15_gram2080_right.bind (run row17503Orientation.signs 12 0x93a89183a94193a89183a94193a89184918384a1a381a941) = box17503_15_gram2084_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a89183a94193a89183a94193a89184918384a1a381a941 box17503_15_gram2084_run0_eq (box17503_15_gram2084_run8_eq)

private def box17503_15_gram2084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2084_run8 0 0 8 10 (-35333929003348) false).map Grid.toRows)
private def box17503_15_gram2084_left : Option (Grid 11) := box17503_15_gram2084_leftRows.map Grid.ofRows
private theorem box17503_15_gram2084_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2084_run8 0 0 8 10 (-35333929003348) false = box17503_15_gram2084_left := by decide +kernel

private def box17503_15_gram2084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2084_run8 0 0 8 10 (-35333929003348) true).map Grid.toRows)
private def box17503_15_gram2084_right : Option (Grid 11) := box17503_15_gram2084_rightRows.map Grid.ofRows
private theorem box17503_15_gram2084_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2084_run8 0 0 8 10 (-35333929003348) true = box17503_15_gram2084_right := by decide +kernel

private def box17503_15_gram2085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2084_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a853a851a850a89184918384a1a081a941))).map Grid.toRows)
private def box17503_15_gram2085_run0 : Option (Grid 11) := box17503_15_gram2085_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2085_run0_eq : (box17503_15_gram2084_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a853a851a850a89184918384a1a081a941)) = box17503_15_gram2085_run0 := by decide +kernel

private def box17503_15_gram2085_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2085_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a8))).map Grid.toRows)
private def box17503_15_gram2085_run8 : Option (Grid 11) := box17503_15_gram2085_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2085_run8_eq : (box17503_15_gram2085_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a8)) = box17503_15_gram2085_run8 := by decide +kernel

private def box17503_15_gram2085_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2085_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769052725197a895a89276954375a154a192a1))).map Grid.toRows)
private def box17503_15_gram2085_run16 : Option (Grid 11) := box17503_15_gram2085_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2085_run16_eq : (box17503_15_gram2085_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041409892769052725197a895a89276954375a154a192a1)) = box17503_15_gram2085_run16 := by decide +kernel

private def box17503_15_gram2085_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2085_run16.bind (run row17503Orientation.signs 7 0x905290a150a1a041409892769052))).map Grid.toRows)
private def box17503_15_gram2085_run24 : Option (Grid 11) := box17503_15_gram2085_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2085_run24_eq : (box17503_15_gram2085_run16.bind (run row17503Orientation.signs 7 0x905290a150a1a041409892769052)) = box17503_15_gram2085_run24 := by decide +kernel

private theorem box17503_15_gram2085_run : box17503_15_gram2084_left.bind (run row17503Orientation.signs 31 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a853a851a850a89184918384a1a081a941) = box17503_15_gram2085_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a853a851a850a89184918384a1a081a941 box17503_15_gram2085_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a8 box17503_15_gram2085_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x905290a150a1a041409892769052725197a895a89276954375a154a192a1 box17503_15_gram2085_run16_eq (box17503_15_gram2085_run24_eq)))

def box17503_15_gram2085 : Tree 11 := .close 31 0x905290a150a1a041409892769052725197a895a89276954375a154a192a14381a2517251a941215097a875a893a853a851a850a89184918384a1a081a941
private theorem box17503_15_gram2085_checked : box17503_15_gram2085.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2084_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2085_run (by decide +kernel)

private def box17503_15_gram2086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2084_right.bind (run row17503Orientation.signs 8 0x97a893a8918354a192a1a251a941215095a893a851a850a89184918387a184a1a081))).map Grid.toRows)
private def box17503_15_gram2086_run0 : Option (Grid 11) := box17503_15_gram2086_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2086_run0_eq : (box17503_15_gram2084_right.bind (run row17503Orientation.signs 8 0x97a893a8918354a192a1a251a941215095a893a851a850a89184918387a184a1a081)) = box17503_15_gram2086_run0 := by decide +kernel

private def box17503_15_gram2086_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2086_run0.bind (run row17503Orientation.signs 8 0x97a893a8918354a192a1a251a941215095a8))).map Grid.toRows)
private def box17503_15_gram2086_run8 : Option (Grid 11) := box17503_15_gram2086_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2086_run8_eq : (box17503_15_gram2086_run0.bind (run row17503Orientation.signs 8 0x97a893a8918354a192a1a251a941215095a8)) = box17503_15_gram2086_run8 := by decide +kernel

private def box17503_15_gram2086_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2086_run8.bind (run row17503Orientation.signs 1 0x97a8))).map Grid.toRows)
private def box17503_15_gram2086_run16 : Option (Grid 11) := box17503_15_gram2086_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2086_run16_eq : (box17503_15_gram2086_run8.bind (run row17503Orientation.signs 1 0x97a8)) = box17503_15_gram2086_run16 := by decide +kernel

private theorem box17503_15_gram2086_run : box17503_15_gram2084_right.bind (run row17503Orientation.signs 17 0x97a893a8918354a192a1a251a941215095a893a851a850a89184918387a184a1a081) = box17503_15_gram2086_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x97a893a8918354a192a1a251a941215095a893a851a850a89184918387a184a1a081 box17503_15_gram2086_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x97a893a8918354a192a1a251a941215095a8 box17503_15_gram2086_run8_eq (box17503_15_gram2086_run16_eq))

private def box17503_15_gram2086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2086_run16 0 0 1 8 (195128340053689) false).map Grid.toRows)
private def box17503_15_gram2086_left : Option (Grid 11) := box17503_15_gram2086_leftRows.map Grid.ofRows
private theorem box17503_15_gram2086_left_eq : splitChild? row17503Orientation.signs box17503_15_gram2086_run16 0 0 1 8 (195128340053689) false = box17503_15_gram2086_left := by decide +kernel

private def box17503_15_gram2086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram2086_run16 0 0 1 8 (195128340053689) true).map Grid.toRows)
private def box17503_15_gram2086_right : Option (Grid 11) := box17503_15_gram2086_rightRows.map Grid.ofRows
private theorem box17503_15_gram2086_right_eq : splitChild? row17503Orientation.signs box17503_15_gram2086_run16 0 0 1 8 (195128340053689) true = box17503_15_gram2086_right := by decide +kernel

private def box17503_15_gram2087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2086_left.bind (run row17503Orientation.signs 8 0x907660546592976292a1a25172514051a941215075a851a890a870a850a87296918487a184a1a081a94195418031))).map Grid.toRows)
private def box17503_15_gram2087_run0 : Option (Grid 11) := box17503_15_gram2087_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2087_run0_eq : (box17503_15_gram2086_left.bind (run row17503Orientation.signs 8 0x907660546592976292a1a25172514051a941215075a851a890a870a850a87296918487a184a1a081a94195418031)) = box17503_15_gram2087_run0 := by decide +kernel

private def box17503_15_gram2087_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2087_run0.bind (run row17503Orientation.signs 8 0x907660546592976292a1a25172514051a941215075a851a890a870a850a8))).map Grid.toRows)
private def box17503_15_gram2087_run8 : Option (Grid 11) := box17503_15_gram2087_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2087_run8_eq : (box17503_15_gram2087_run0.bind (run row17503Orientation.signs 8 0x907660546592976292a1a25172514051a941215075a851a890a870a850a8)) = box17503_15_gram2087_run8 := by decide +kernel

private def box17503_15_gram2087_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2087_run8.bind (run row17503Orientation.signs 7 0x907660546592976292a1a2517251))).map Grid.toRows)
private def box17503_15_gram2087_run16 : Option (Grid 11) := box17503_15_gram2087_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2087_run16_eq : (box17503_15_gram2087_run8.bind (run row17503Orientation.signs 7 0x907660546592976292a1a2517251)) = box17503_15_gram2087_run16 := by decide +kernel

private theorem box17503_15_gram2087_run : box17503_15_gram2086_left.bind (run row17503Orientation.signs 23 0x907660546592976292a1a25172514051a941215075a851a890a870a850a87296918487a184a1a081a94195418031) = box17503_15_gram2087_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x907660546592976292a1a25172514051a941215075a851a890a870a850a87296918487a184a1a081a94195418031 box17503_15_gram2087_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x907660546592976292a1a25172514051a941215075a851a890a870a850a8 box17503_15_gram2087_run8_eq (box17503_15_gram2087_run16_eq))

def box17503_15_gram2087 : Tree 11 := .close 23 0x907660546592976292a1a25172514051a941215075a851a890a870a850a87296918487a184a1a081a94195418031
private theorem box17503_15_gram2087_checked : box17503_15_gram2087.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2086_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2087_run (by decide +kernel)

private def box17503_15_gram2088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2086_right.bind (run row17503Orientation.signs 8 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296918487a3918384a1a381a081a9418031))).map Grid.toRows)
private def box17503_15_gram2088_run0 : Option (Grid 11) := box17503_15_gram2088_run0Rows.map Grid.ofRows
private theorem box17503_15_gram2088_run0_eq : (box17503_15_gram2086_right.bind (run row17503Orientation.signs 8 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296918487a3918384a1a381a081a9418031)) = box17503_15_gram2088_run0 := by decide +kernel

private def box17503_15_gram2088_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2088_run0.bind (run row17503Orientation.signs 8 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296))).map Grid.toRows)
private def box17503_15_gram2088_run8 : Option (Grid 11) := box17503_15_gram2088_run8Rows.map Grid.ofRows
private theorem box17503_15_gram2088_run8_eq : (box17503_15_gram2088_run0.bind (run row17503Orientation.signs 8 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296)) = box17503_15_gram2088_run8 := by decide +kernel

private def box17503_15_gram2088_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2088_run8.bind (run row17503Orientation.signs 8 0x90766054709365929762905292a1a25172514051a94195412150))).map Grid.toRows)
private def box17503_15_gram2088_run16 : Option (Grid 11) := box17503_15_gram2088_run16Rows.map Grid.ofRows
private theorem box17503_15_gram2088_run16_eq : (box17503_15_gram2088_run8.bind (run row17503Orientation.signs 8 0x90766054709365929762905292a1a25172514051a94195412150)) = box17503_15_gram2088_run16 := by decide +kernel

private def box17503_15_gram2088_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram2088_run16.bind (run row17503Orientation.signs 5 0x90766054709365929762))).map Grid.toRows)
private def box17503_15_gram2088_run24 : Option (Grid 11) := box17503_15_gram2088_run24Rows.map Grid.ofRows
private theorem box17503_15_gram2088_run24_eq : (box17503_15_gram2088_run16.bind (run row17503Orientation.signs 5 0x90766054709365929762)) = box17503_15_gram2088_run24 := by decide +kernel

private theorem box17503_15_gram2088_run : box17503_15_gram2086_right.bind (run row17503Orientation.signs 29 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296918487a3918384a1a381a081a9418031) = box17503_15_gram2088_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296918487a3918384a1a381a081a9418031 box17503_15_gram2088_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296 box17503_15_gram2088_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90766054709365929762905292a1a25172514051a94195412150 box17503_15_gram2088_run16_eq (box17503_15_gram2088_run24_eq)))

def box17503_15_gram2088 : Tree 11 := .close 29 0x90766054709365929762905292a1a25172514051a9419541215097a875a893a851a890a870a850a87296918487a3918384a1a381a081a9418031
private theorem box17503_15_gram2088_checked : box17503_15_gram2088.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2086_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram2088_run (by decide +kernel)

def box17503_15_gram2086 : Tree 11 := .split 17 0x97a893a8918354a192a1a251a941215095a893a851a850a89184918387a184a1a081 1 8 (195128340053689) box17503_15_gram2087 box17503_15_gram2088
private theorem box17503_15_gram2086_checked : box17503_15_gram2086.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2084_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2086_run box17503_15_gram2086_left_eq box17503_15_gram2086_right_eq box17503_15_gram2087_checked box17503_15_gram2088_checked

def box17503_15_gram2084 : Tree 11 := .split 12 0x93a89183a94193a89183a94193a89184918384a1a381a941 8 10 (-35333929003348) box17503_15_gram2085 box17503_15_gram2086
private theorem box17503_15_gram2084_checked : box17503_15_gram2084.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2080_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2084_run box17503_15_gram2084_left_eq box17503_15_gram2084_right_eq box17503_15_gram2085_checked box17503_15_gram2086_checked

def box17503_15_gram2080 : Tree 11 := .split 8 0x93819183938190419184918384a18031 1 10 (109005771662428) box17503_15_gram2081 box17503_15_gram2084
private theorem box17503_15_gram2080_checked : box17503_15_gram2080.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2072_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2080_run box17503_15_gram2080_left_eq box17503_15_gram2080_right_eq box17503_15_gram2081_checked box17503_15_gram2084_checked

def box17503_15_gram2072 : Tree 11 := .split 4 0x87a187a575a151a8 1 8 (189161105121101) box17503_15_gram2073 box17503_15_gram2080
private theorem box17503_15_gram2072_checked : box17503_15_gram2072.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2058_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2072_run box17503_15_gram2072_left_eq box17503_15_gram2072_right_eq box17503_15_gram2073_checked box17503_15_gram2080_checked

def box17503_15_gram2058 : Tree 11 := .split 0 0x0 8 10 (-41473249224938) box17503_15_gram2059 box17503_15_gram2072
theorem box17503_15_gram2058_checked : box17503_15_gram2058.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram2057_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram2058_run box17503_15_gram2058_left_eq box17503_15_gram2058_right_eq box17503_15_gram2059_checked box17503_15_gram2072_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
