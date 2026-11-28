module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1932_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1918_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_13_gram1932_run0 : Option (Grid 11) := box17503_13_gram1932_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1932_run0_eq : (box17503_13_gram1918_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_13_gram1932_run0 := by decide +kernel

private theorem box17503_13_gram1932_run : box17503_13_gram1918_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_13_gram1932_run0 :=
  box17503_13_gram1932_run0_eq

private def box17503_13_gram1932_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1932_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1932_left : Option (Grid 11) := box17503_13_gram1932_leftRows.map Grid.ofRows
private theorem box17503_13_gram1932_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1932_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1932_left := by decide +kernel

private def box17503_13_gram1932_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1932_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1932_right : Option (Grid 11) := box17503_13_gram1932_rightRows.map Grid.ofRows
private theorem box17503_13_gram1932_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1932_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1932_right := by decide +kernel

private def box17503_13_gram1933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1932_left.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_13_gram1933_run0 : Option (Grid 11) := box17503_13_gram1933_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1933_run0_eq : (box17503_13_gram1932_left.bind (run row17503Orientation.signs 1 0xa285)) = box17503_13_gram1933_run0 := by decide +kernel

private theorem box17503_13_gram1933_run : box17503_13_gram1932_left.bind (run row17503Orientation.signs 1 0xa285) = box17503_13_gram1933_run0 :=
  box17503_13_gram1933_run0_eq

private def box17503_13_gram1933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1933_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1933_left : Option (Grid 11) := box17503_13_gram1933_leftRows.map Grid.ofRows
private theorem box17503_13_gram1933_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1933_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1933_left := by decide +kernel

private def box17503_13_gram1933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1933_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1933_right : Option (Grid 11) := box17503_13_gram1933_rightRows.map Grid.ofRows
private theorem box17503_13_gram1933_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1933_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1933_right := by decide +kernel

private def box17503_13_gram1934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1933_left.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a09381408151a8918487a3918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1934_run0 : Option (Grid 11) := box17503_13_gram1934_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1934_run0_eq : (box17503_13_gram1933_left.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a09381408151a8918487a3918384a1a3819381a0818031)) = box17503_13_gram1934_run0 := by decide +kernel

private def box17503_13_gram1934_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1934_run0.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a09381408151a8))).map Grid.toRows)
private def box17503_13_gram1934_run8 : Option (Grid 11) := box17503_13_gram1934_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1934_run8_eq : (box17503_13_gram1934_run0.bind (run row17503Orientation.signs 8 0x93a8a9419184918384a09381408151a8)) = box17503_13_gram1934_run8 := by decide +kernel

private theorem box17503_13_gram1934_run : box17503_13_gram1933_left.bind (run row17503Orientation.signs 16 0x93a8a9419184918384a09381408151a8918487a3918384a1a3819381a0818031) = box17503_13_gram1934_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x93a8a9419184918384a09381408151a8918487a3918384a1a3819381a0818031 box17503_13_gram1934_run0_eq (box17503_13_gram1934_run8_eq)

private def box17503_13_gram1934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1934_run8 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1934_left : Option (Grid 11) := box17503_13_gram1934_leftRows.map Grid.ofRows
private theorem box17503_13_gram1934_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1934_run8 0 0 1 10 (144535717181143) false = box17503_13_gram1934_left := by decide +kernel

private def box17503_13_gram1934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1934_run8 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1934_right : Option (Grid 11) := box17503_13_gram1934_rightRows.map Grid.ofRows
private theorem box17503_13_gram1934_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1934_run8 0 0 1 10 (144535717181143) true = box17503_13_gram1934_right := by decide +kernel

private def box17503_13_gram1935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1934_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a89184918387a184a154a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_13_gram1935_run0 : Option (Grid 11) := box17503_13_gram1935_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run0_eq : (box17503_13_gram1934_left.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a89184918387a184a154a140a1a381a081a251a941)) = box17503_13_gram1935_run0 := by decide +kernel

private def box17503_13_gram1935_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1935_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a891849183))).map Grid.toRows)
private def box17503_13_gram1935_run8 : Option (Grid 11) := box17503_13_gram1935_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run8_eq : (box17503_13_gram1935_run0.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a891849183)) = box17503_13_gram1935_run8 := by decide +kernel

private def box17503_13_gram1935_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1935_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a941))).map Grid.toRows)
private def box17503_13_gram1935_run16 : Option (Grid 11) := box17503_13_gram1935_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run16_eq : (box17503_13_gram1935_run8.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a941)) = box17503_13_gram1935_run16 := by decide +kernel

private def box17503_13_gram1935_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1935_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285))).map Grid.toRows)
private def box17503_13_gram1935_run24 : Option (Grid 11) := box17503_13_gram1935_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run24_eq : (box17503_13_gram1935_run16.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285)) = box17503_13_gram1935_run24 := by decide +kernel

private def box17503_13_gram1935_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1935_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0))).map Grid.toRows)
private def box17503_13_gram1935_run32 : Option (Grid 11) := box17503_13_gram1935_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run32_eq : (box17503_13_gram1935_run24.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0)) = box17503_13_gram1935_run32 := by decide +kernel

private def box17503_13_gram1935_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1935_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285))).map Grid.toRows)
private def box17503_13_gram1935_run40 : Option (Grid 11) := box17503_13_gram1935_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run40_eq : (box17503_13_gram1935_run32.bind (run row17503Orientation.signs 8 0x905290a150a1a041a9809580a940954040989062923132a02130a285)) = box17503_13_gram1935_run40 := by decide +kernel

private def box17503_13_gram1935_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1935_run40.bind (run row17503Orientation.signs 6 0x905290a150a1a041a9809580))).map Grid.toRows)
private def box17503_13_gram1935_run48 : Option (Grid 11) := box17503_13_gram1935_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1935_run48_eq : (box17503_13_gram1935_run40.bind (run row17503Orientation.signs 6 0x905290a150a1a041a9809580)) = box17503_13_gram1935_run48 := by decide +kernel

private theorem box17503_13_gram1935_run : box17503_13_gram1934_left.bind (run row17503Orientation.signs 54 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a89184918387a184a154a140a1a381a081a251a941) = box17503_13_gram1935_run48 :=
  run_from_eq row17503Orientation.signs 8 46 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a89184918387a184a154a140a1a381a081a251a941 box17503_13_gram1935_run0_eq (run_from_eq row17503Orientation.signs 8 38 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a891849183 box17503_13_gram1935_run8_eq (run_from_eq row17503Orientation.signs 8 30 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a941 box17503_13_gram1935_run16_eq (run_from_eq row17503Orientation.signs 8 22 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285 box17503_13_gram1935_run24_eq (run_from_eq row17503Orientation.signs 8 14 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0 box17503_13_gram1935_run32_eq (run_from_eq row17503Orientation.signs 8 6 0x905290a150a1a041a9809580a940954040989062923132a02130a285 box17503_13_gram1935_run40_eq (box17503_13_gram1935_run48_eq))))))

def box17503_13_gram1935 : Tree 11 := .close 54 0x905290a150a1a041a9809580a940954040989062923132a02130a285607282a032a07296a285923182a032a0213090a8a285978182a032a0a2853285918382a093a8a2859184a9434381a94184a082a093a853a870a850a89184918387a184a154a140a1a381a081a251a941
private theorem box17503_13_gram1935_checked : box17503_13_gram1935.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1934_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1935_run (by decide +kernel)

private def box17503_13_gram1936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1934_right.bind (run row17503Orientation.signs 8 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0a28582a04381a25151a840a1a381a041))).map Grid.toRows)
private def box17503_13_gram1936_run0 : Option (Grid 11) := box17503_13_gram1936_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1936_run0_eq : (box17503_13_gram1934_right.bind (run row17503Orientation.signs 8 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0a28582a04381a25151a840a1a381a041)) = box17503_13_gram1936_run0 := by decide +kernel

private def box17503_13_gram1936_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1936_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0))).map Grid.toRows)
private def box17503_13_gram1936_run8 : Option (Grid 11) := box17503_13_gram1936_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1936_run8_eq : (box17503_13_gram1936_run0.bind (run row17503Orientation.signs 8 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0)) = box17503_13_gram1936_run8 := by decide +kernel

private def box17503_13_gram1936_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1936_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a042a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_13_gram1936_run16 : Option (Grid 11) := box17503_13_gram1936_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1936_run16_eq : (box17503_13_gram1936_run8.bind (run row17503Orientation.signs 8 0x4298a285923182a042a0a28582a0a28582a0a28582a0a285)) = box17503_13_gram1936_run16 := by decide +kernel

private def box17503_13_gram1936_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1936_run16.bind (run row17503Orientation.signs 4 0x4298a285923182a0))).map Grid.toRows)
private def box17503_13_gram1936_run24 : Option (Grid 11) := box17503_13_gram1936_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1936_run24_eq : (box17503_13_gram1936_run16.bind (run row17503Orientation.signs 4 0x4298a285923182a0)) = box17503_13_gram1936_run24 := by decide +kernel

private theorem box17503_13_gram1936_run : box17503_13_gram1934_right.bind (run row17503Orientation.signs 28 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0a28582a04381a25151a840a1a381a041) = box17503_13_gram1936_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0a28582a04381a25151a840a1a381a041 box17503_13_gram1936_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0 box17503_13_gram1936_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4298a285923182a042a0a28582a0a28582a0a28582a0a285 box17503_13_gram1936_run16_eq (box17503_13_gram1936_run24_eq)))

private def box17503_13_gram1936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1936_run24 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1936_left : Option (Grid 11) := box17503_13_gram1936_leftRows.map Grid.ofRows
private theorem box17503_13_gram1936_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1936_run24 0 0 8 10 (-20757655685272) false = box17503_13_gram1936_left := by decide +kernel

private def box17503_13_gram1936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1936_run24 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1936_right : Option (Grid 11) := box17503_13_gram1936_rightRows.map Grid.ofRows
private theorem box17503_13_gram1936_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1936_run24 0 0 8 10 (-20757655685272) true = box17503_13_gram1936_right := by decide +kernel

private def box17503_13_gram1937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1936_left.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a143813240213093a892a851a850a84298a285a94384a1a381))).map Grid.toRows)
private def box17503_13_gram1937_run0 : Option (Grid 11) := box17503_13_gram1937_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1937_run0_eq : (box17503_13_gram1936_left.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a143813240213093a892a851a850a84298a285a94384a1a381)) = box17503_13_gram1937_run0 := by decide +kernel

private def box17503_13_gram1937_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1937_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a143813240213093a8))).map Grid.toRows)
private def box17503_13_gram1937_run8 : Option (Grid 11) := box17503_13_gram1937_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1937_run8_eq : (box17503_13_gram1937_run0.bind (run row17503Orientation.signs 8 0x542121305120321021a4429354a143813240213093a8)) = box17503_13_gram1937_run8 := by decide +kernel

private def box17503_13_gram1937_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1937_run8.bind (run row17503Orientation.signs 3 0x542121305120))).map Grid.toRows)
private def box17503_13_gram1937_run16 : Option (Grid 11) := box17503_13_gram1937_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1937_run16_eq : (box17503_13_gram1937_run8.bind (run row17503Orientation.signs 3 0x542121305120)) = box17503_13_gram1937_run16 := by decide +kernel

private theorem box17503_13_gram1937_run : box17503_13_gram1936_left.bind (run row17503Orientation.signs 19 0x542121305120321021a4429354a143813240213093a892a851a850a84298a285a94384a1a381) = box17503_13_gram1937_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x542121305120321021a4429354a143813240213093a892a851a850a84298a285a94384a1a381 box17503_13_gram1937_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x542121305120321021a4429354a143813240213093a8 box17503_13_gram1937_run8_eq (box17503_13_gram1937_run16_eq))

def box17503_13_gram1937 : Tree 11 := .close 19 0x542121305120321021a4429354a143813240213093a892a851a850a84298a285a94384a1a381
private theorem box17503_13_gram1937_checked : box17503_13_gram1937.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1936_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1937_run (by decide +kernel)

private def box17503_13_gram1938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1936_right.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a94384a140a1a3814381a08184a082a03240))).map Grid.toRows)
private def box17503_13_gram1938_run0 : Option (Grid 11) := box17503_13_gram1938_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1938_run0_eq : (box17503_13_gram1936_right.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a94384a140a1a3814381a08184a082a03240)) = box17503_13_gram1938_run0 := by decide +kernel

private def box17503_13_gram1938_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1938_run0.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a943))).map Grid.toRows)
private def box17503_13_gram1938_run8 : Option (Grid 11) := box17503_13_gram1938_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1938_run8_eq : (box17503_13_gram1938_run0.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a943)) = box17503_13_gram1938_run8 := by decide +kernel

private def box17503_13_gram1938_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1938_run8.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321021a4918442933240))).map Grid.toRows)
private def box17503_13_gram1938_run16 : Option (Grid 11) := box17503_13_gram1938_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1938_run16_eq : (box17503_13_gram1938_run8.bind (run row17503Orientation.signs 8 0x943242a1a251a24192319321432121305120321021a4918442933240)) = box17503_13_gram1938_run16 := by decide +kernel

private def box17503_13_gram1938_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1938_run16.bind (run row17503Orientation.signs 6 0x943242a1a251a24192319321))).map Grid.toRows)
private def box17503_13_gram1938_run24 : Option (Grid 11) := box17503_13_gram1938_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1938_run24_eq : (box17503_13_gram1938_run16.bind (run row17503Orientation.signs 6 0x943242a1a251a24192319321)) = box17503_13_gram1938_run24 := by decide +kernel

private theorem box17503_13_gram1938_run : box17503_13_gram1936_right.bind (run row17503Orientation.signs 30 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a94384a140a1a3814381a08184a082a03240) = box17503_13_gram1938_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a94384a140a1a3814381a08184a082a03240 box17503_13_gram1938_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a943 box17503_13_gram1938_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x943242a1a251a24192319321432121305120321021a4918442933240 box17503_13_gram1938_run16_eq (box17503_13_gram1938_run24_eq)))

def box17503_13_gram1938 : Tree 11 := .close 30 0x943242a1a251a24192319321432121305120321021a4918442933240213093a892a851a850a84298a285a94384a140a1a3814381a08184a082a03240
private theorem box17503_13_gram1938_checked : box17503_13_gram1938.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1936_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1938_run (by decide +kernel)

def box17503_13_gram1936 : Tree 11 := .split 28 0x4298a285923182a042a0a28582a0a28582a0a28582a0a28582a032a0a28582a0a28582a0a28582a0a28582a04381a25151a840a1a381a041 8 10 (-20757655685272) box17503_13_gram1937 box17503_13_gram1938
private theorem box17503_13_gram1936_checked : box17503_13_gram1936.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1934_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1936_run box17503_13_gram1936_left_eq box17503_13_gram1936_right_eq box17503_13_gram1937_checked box17503_13_gram1938_checked

def box17503_13_gram1934 : Tree 11 := .split 16 0x93a8a9419184918384a09381408151a8918487a3918384a1a3819381a0818031 1 10 (144535717181143) box17503_13_gram1935 box17503_13_gram1936
private theorem box17503_13_gram1934_checked : box17503_13_gram1934.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1933_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1934_run box17503_13_gram1934_left_eq box17503_13_gram1934_right_eq box17503_13_gram1935_checked box17503_13_gram1936_checked

private def box17503_13_gram1939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1933_right.bind (run row17503Orientation.signs 2 0x93818031))).map Grid.toRows)
private def box17503_13_gram1939_run0 : Option (Grid 11) := box17503_13_gram1939_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1939_run0_eq : (box17503_13_gram1933_right.bind (run row17503Orientation.signs 2 0x93818031)) = box17503_13_gram1939_run0 := by decide +kernel

private theorem box17503_13_gram1939_run : box17503_13_gram1933_right.bind (run row17503Orientation.signs 2 0x93818031) = box17503_13_gram1939_run0 :=
  box17503_13_gram1939_run0_eq

private def box17503_13_gram1939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1939_run0 0 0 1 10 (144535717181143) false).map Grid.toRows)
private def box17503_13_gram1939_left : Option (Grid 11) := box17503_13_gram1939_leftRows.map Grid.ofRows
private theorem box17503_13_gram1939_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1939_run0 0 0 1 10 (144535717181143) false = box17503_13_gram1939_left := by decide +kernel

private def box17503_13_gram1939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1939_run0 0 0 1 10 (144535717181143) true).map Grid.toRows)
private def box17503_13_gram1939_right : Option (Grid 11) := box17503_13_gram1939_rightRows.map Grid.ofRows
private theorem box17503_13_gram1939_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1939_run0 0 0 1 10 (144535717181143) true = box17503_13_gram1939_right := by decide +kernel

private def box17503_13_gram1940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1939_left.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1940_run0 : Option (Grid 11) := box17503_13_gram1940_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1940_run0_eq : (box17503_13_gram1939_left.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081)) = box17503_13_gram1940_run0 := by decide +kernel

private def box17503_13_gram1940_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1940_run0.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381))).map Grid.toRows)
private def box17503_13_gram1940_run8 : Option (Grid 11) := box17503_13_gram1940_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1940_run8_eq : (box17503_13_gram1940_run0.bind (run row17503Orientation.signs 8 0x9183a251213093a832544251a941213032549183425193a854a14381)) = box17503_13_gram1940_run8 := by decide +kernel

private def box17503_13_gram1940_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1940_run8.bind (run row17503Orientation.signs 6 0x9183a251213093a832544251))).map Grid.toRows)
private def box17503_13_gram1940_run16 : Option (Grid 11) := box17503_13_gram1940_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1940_run16_eq : (box17503_13_gram1940_run8.bind (run row17503Orientation.signs 6 0x9183a251213093a832544251)) = box17503_13_gram1940_run16 := by decide +kernel

private theorem box17503_13_gram1940_run : box17503_13_gram1939_left.bind (run row17503Orientation.signs 22 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081) = box17503_13_gram1940_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081 box17503_13_gram1940_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x9183a251213093a832544251a941213032549183425193a854a14381 box17503_13_gram1940_run8_eq (box17503_13_gram1940_run16_eq))

private def box17503_13_gram1940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1940_run16 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1940_left : Option (Grid 11) := box17503_13_gram1940_leftRows.map Grid.ofRows
private theorem box17503_13_gram1940_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1940_run16 0 0 8 10 (-20757655685272) false = box17503_13_gram1940_left := by decide +kernel

private def box17503_13_gram1940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1940_run16 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1940_right : Option (Grid 11) := box17503_13_gram1940_rightRows.map Grid.ofRows
private theorem box17503_13_gram1940_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1940_run16 0 0 8 10 (-20757655685272) true = box17503_13_gram1940_right := by decide +kernel

private def box17503_13_gram1941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1940_left.bind (run row17503Orientation.signs 8 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8a28587a384a140a1a381a081a94182a0))).map Grid.toRows)
private def box17503_13_gram1941_run0 : Option (Grid 11) := box17503_13_gram1941_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1941_run0_eq : (box17503_13_gram1940_left.bind (run row17503Orientation.signs 8 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8a28587a384a140a1a381a081a94182a0)) = box17503_13_gram1941_run0 := by decide +kernel

private def box17503_13_gram1941_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1941_run0.bind (run row17503Orientation.signs 8 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8))).map Grid.toRows)
private def box17503_13_gram1941_run8 : Option (Grid 11) := box17503_13_gram1941_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1941_run8_eq : (box17503_13_gram1941_run0.bind (run row17503Orientation.signs 8 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8)) = box17503_13_gram1941_run8 := by decide +kernel

private def box17503_13_gram1941_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1941_run8.bind (run row17503Orientation.signs 8 0x8410409890629285607282a072969285954354a14381))).map Grid.toRows)
private def box17503_13_gram1941_run16 : Option (Grid 11) := box17503_13_gram1941_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1941_run16_eq : (box17503_13_gram1941_run8.bind (run row17503Orientation.signs 8 0x8410409890629285607282a072969285954354a14381)) = box17503_13_gram1941_run16 := by decide +kernel

private def box17503_13_gram1941_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1941_run16.bind (run row17503Orientation.signs 3 0x841040989062))).map Grid.toRows)
private def box17503_13_gram1941_run24 : Option (Grid 11) := box17503_13_gram1941_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1941_run24_eq : (box17503_13_gram1941_run16.bind (run row17503Orientation.signs 3 0x841040989062)) = box17503_13_gram1941_run24 := by decide +kernel

private theorem box17503_13_gram1941_run : box17503_13_gram1940_left.bind (run row17503Orientation.signs 27 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8a28587a384a140a1a381a081a94182a0) = box17503_13_gram1941_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8a28587a384a140a1a381a081a94182a0 box17503_13_gram1941_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8 box17503_13_gram1941_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x8410409890629285607282a072969285954354a14381 box17503_13_gram1941_run16_eq (box17503_13_gram1941_run24_eq)))

def box17503_13_gram1941 : Tree 11 := .close 27 0x8410409890629285607282a072969285954354a14381a25182a0215097a853a851a870a850a8a28587a384a140a1a381a081a94182a0
private theorem box17503_13_gram1941_checked : box17503_13_gram1941.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1940_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1941_run (by decide +kernel)

private def box17503_13_gram1942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1940_right.bind (run row17503Orientation.signs 8 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a870a850a8918487a384a140a1a381a081))).map Grid.toRows)
private def box17503_13_gram1942_run0 : Option (Grid 11) := box17503_13_gram1942_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1942_run0_eq : (box17503_13_gram1940_right.bind (run row17503Orientation.signs 8 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a870a850a8918487a384a140a1a381a081)) = box17503_13_gram1942_run0 := by decide +kernel

private def box17503_13_gram1942_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1942_run0.bind (run row17503Orientation.signs 8 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a8))).map Grid.toRows)
private def box17503_13_gram1942_run8 : Option (Grid 11) := box17503_13_gram1942_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1942_run8_eq : (box17503_13_gram1942_run0.bind (run row17503Orientation.signs 8 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a8)) = box17503_13_gram1942_run8 := by decide +kernel

private def box17503_13_gram1942_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1942_run8.bind (run row17503Orientation.signs 8 0x80949062605161206194219360723240729642969251425140519231645021303254))).map Grid.toRows)
private def box17503_13_gram1942_run16 : Option (Grid 11) := box17503_13_gram1942_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1942_run16_eq : (box17503_13_gram1942_run8.bind (run row17503Orientation.signs 8 0x80949062605161206194219360723240729642969251425140519231645021303254)) = box17503_13_gram1942_run16 := by decide +kernel

private def box17503_13_gram1942_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1942_run16.bind (run row17503Orientation.signs 8 0x809490626051612061942193607232407296))).map Grid.toRows)
private def box17503_13_gram1942_run24 : Option (Grid 11) := box17503_13_gram1942_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1942_run24_eq : (box17503_13_gram1942_run16.bind (run row17503Orientation.signs 8 0x809490626051612061942193607232407296)) = box17503_13_gram1942_run24 := by decide +kernel

private def box17503_13_gram1942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1942_run24.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_13_gram1942_run32 : Option (Grid 11) := box17503_13_gram1942_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1942_run32_eq : (box17503_13_gram1942_run24.bind (run row17503Orientation.signs 1 0x8094)) = box17503_13_gram1942_run32 := by decide +kernel

private theorem box17503_13_gram1942_run : box17503_13_gram1940_right.bind (run row17503Orientation.signs 33 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a870a850a8918487a384a140a1a381a081) = box17503_13_gram1942_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a870a850a8918487a384a140a1a381a081 box17503_13_gram1942_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a8 box17503_13_gram1942_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x80949062605161206194219360723240729642969251425140519231645021303254 box17503_13_gram1942_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x809490626051612061942193607232407296 box17503_13_gram1942_run24_eq (box17503_13_gram1942_run32_eq))))

def box17503_13_gram1942 : Tree 11 := .close 33 0x80949062605161206194219360723240729642969251425140519231645021303254954354a1657197a895a875a853a851a870a850a8918487a384a140a1a381a081
private theorem box17503_13_gram1942_checked : box17503_13_gram1942.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1940_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1942_run (by decide +kernel)

def box17503_13_gram1940 : Tree 11 := .split 22 0x9183a251213093a832544251a941213032549183425193a854a14381a94153a851a89184918384a1a381a081 8 10 (-20757655685272) box17503_13_gram1941 box17503_13_gram1942
private theorem box17503_13_gram1940_checked : box17503_13_gram1940.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1939_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1940_run box17503_13_gram1940_left_eq box17503_13_gram1940_right_eq box17503_13_gram1941_checked box17503_13_gram1942_checked

private def box17503_13_gram1943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1939_right.bind (run row17503Orientation.signs 8 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a851a851a49184918384a154a1a381a081))).map Grid.toRows)
private def box17503_13_gram1943_run0 : Option (Grid 11) := box17503_13_gram1943_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1943_run0_eq : (box17503_13_gram1939_right.bind (run row17503Orientation.signs 8 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a851a851a49184918384a154a1a381a081)) = box17503_13_gram1943_run0 := by decide +kernel

private def box17503_13_gram1943_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1943_run0.bind (run row17503Orientation.signs 8 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a8))).map Grid.toRows)
private def box17503_13_gram1943_run8 : Option (Grid 11) := box17503_13_gram1943_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1943_run8_eq : (box17503_13_gram1943_run0.bind (run row17503Orientation.signs 8 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a8)) = box17503_13_gram1943_run8 := by decide +kernel

private def box17503_13_gram1943_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1943_run8.bind (run row17503Orientation.signs 8 0xa251213093a851a4325454a14251a941213051a4))).map Grid.toRows)
private def box17503_13_gram1943_run16 : Option (Grid 11) := box17503_13_gram1943_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1943_run16_eq : (box17503_13_gram1943_run8.bind (run row17503Orientation.signs 8 0xa251213093a851a4325454a14251a941213051a4)) = box17503_13_gram1943_run16 := by decide +kernel

private def box17503_13_gram1943_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1943_run16.bind (run row17503Orientation.signs 2 0xa2512130))).map Grid.toRows)
private def box17503_13_gram1943_run24 : Option (Grid 11) := box17503_13_gram1943_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1943_run24_eq : (box17503_13_gram1943_run16.bind (run row17503Orientation.signs 2 0xa2512130)) = box17503_13_gram1943_run24 := by decide +kernel

private theorem box17503_13_gram1943_run : box17503_13_gram1939_right.bind (run row17503Orientation.signs 26 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a851a851a49184918384a154a1a381a081) = box17503_13_gram1943_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a851a851a49184918384a154a1a381a081 box17503_13_gram1943_run0_eq (run_from_eq row17503Orientation.signs 8 10 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a8 box17503_13_gram1943_run8_eq (run_from_eq row17503Orientation.signs 8 2 0xa251213093a851a4325454a14251a941213051a4 box17503_13_gram1943_run16_eq (box17503_13_gram1943_run24_eq)))

private def box17503_13_gram1943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1943_run24 0 0 8 10 (-20757655685272) false).map Grid.toRows)
private def box17503_13_gram1943_left : Option (Grid 11) := box17503_13_gram1943_leftRows.map Grid.ofRows
private theorem box17503_13_gram1943_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1943_run24 0 0 8 10 (-20757655685272) false = box17503_13_gram1943_left := by decide +kernel

private def box17503_13_gram1943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1943_run24 0 0 8 10 (-20757655685272) true).map Grid.toRows)
private def box17503_13_gram1943_right : Option (Grid 11) := box17503_13_gram1943_rightRows.map Grid.ofRows
private theorem box17503_13_gram1943_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1943_run24 0 0 8 10 (-20757655685272) true = box17503_13_gram1943_right := by decide +kernel

private def box17503_13_gram1944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1943_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a890a850a8a28584a140a1a381a08182a0))).map Grid.toRows)
private def box17503_13_gram1944_run0 : Option (Grid 11) := box17503_13_gram1944_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1944_run0_eq : (box17503_13_gram1943_left.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a890a850a8a28584a140a1a381a08182a0)) = box17503_13_gram1944_run0 := by decide +kernel

private def box17503_13_gram1944_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1944_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a8))).map Grid.toRows)
private def box17503_13_gram1944_run8 : Option (Grid 11) := box17503_13_gram1944_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1944_run8_eq : (box17503_13_gram1944_run0.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a8)) = box17503_13_gram1944_run8 := by decide +kernel

private def box17503_13_gram1944_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1944_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490958040989285905282a092859543))).map Grid.toRows)
private def box17503_13_gram1944_run16 : Option (Grid 11) := box17503_13_gram1944_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1944_run16_eq : (box17503_13_gram1944_run8.bind (run row17503Orientation.signs 8 0x8094905250a140a1a0418490958040989285905282a092859543)) = box17503_13_gram1944_run16 := by decide +kernel

private def box17503_13_gram1944_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1944_run16.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041))).map Grid.toRows)
private def box17503_13_gram1944_run24 : Option (Grid 11) := box17503_13_gram1944_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1944_run24_eq : (box17503_13_gram1944_run16.bind (run row17503Orientation.signs 5 0x8094905250a140a1a041)) = box17503_13_gram1944_run24 := by decide +kernel

private theorem box17503_13_gram1944_run : box17503_13_gram1943_left.bind (run row17503Orientation.signs 29 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a890a850a8a28584a140a1a381a08182a0) = box17503_13_gram1944_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a890a850a8a28584a140a1a381a08182a0 box17503_13_gram1944_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a8 box17503_13_gram1944_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x8094905250a140a1a0418490958040989285905282a092859543 box17503_13_gram1944_run16_eq (box17503_13_gram1944_run24_eq)))

def box17503_13_gram1944 : Tree 11 := .close 29 0x8094905250a140a1a0418490958040989285905282a09285954354a14381a25182a0215095a853a851a890a850a8a28584a140a1a381a08182a0
private theorem box17503_13_gram1944_checked : box17503_13_gram1944.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1943_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1944_run (by decide +kernel)

private def box17503_13_gram1945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1943_right.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a870a850a8918487a3918384a1a381a081))).map Grid.toRows)
private def box17503_13_gram1945_run0 : Option (Grid 11) := box17503_13_gram1945_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1945_run0_eq : (box17503_13_gram1943_right.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a870a850a8918487a3918384a1a381a081)) = box17503_13_gram1945_run0 := by decide +kernel

private def box17503_13_gram1945_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1945_run0.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a8))).map Grid.toRows)
private def box17503_13_gram1945_run8 : Option (Grid 11) := box17503_13_gram1945_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1945_run8_eq : (box17503_13_gram1945_run0.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a8)) = box17503_13_gram1945_run8 := by decide +kernel

private def box17503_13_gram1945_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1945_run8.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a432549543))).map Grid.toRows)
private def box17503_13_gram1945_run16 : Option (Grid 11) := box17503_13_gram1945_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1945_run16_eq : (box17503_13_gram1945_run8.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a432549543)) = box17503_13_gram1945_run16 := by decide +kernel

private def box17503_13_gram1945_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1945_run16.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296))).map Grid.toRows)
private def box17503_13_gram1945_run24 : Option (Grid 11) := box17503_13_gram1945_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1945_run24_eq : (box17503_13_gram1945_run16.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296)) = box17503_13_gram1945_run24 := by decide +kernel

private def box17503_13_gram1945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1945_run24.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054))).map Grid.toRows)
private def box17503_13_gram1945_run32 : Option (Grid 11) := box17503_13_gram1945_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1945_run32_eq : (box17503_13_gram1945_run24.bind (run row17503Orientation.signs 8 0x905250a192519541a041958091804098906292856054)) = box17503_13_gram1945_run32 := by decide +kernel

private def box17503_13_gram1945_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1945_run32.bind (run row17503Orientation.signs 3 0x905250a19251))).map Grid.toRows)
private def box17503_13_gram1945_run40 : Option (Grid 11) := box17503_13_gram1945_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1945_run40_eq : (box17503_13_gram1945_run32.bind (run row17503Orientation.signs 3 0x905250a19251)) = box17503_13_gram1945_run40 := by decide +kernel

private theorem box17503_13_gram1945_run : box17503_13_gram1943_right.bind (run row17503Orientation.signs 43 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a870a850a8918487a3918384a1a381a081) = box17503_13_gram1945_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a870a850a8918487a3918384a1a381a081 box17503_13_gram1945_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a8 box17503_13_gram1945_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a432549543 box17503_13_gram1945_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296 box17503_13_gram1945_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x905250a192519541a041958091804098906292856054 box17503_13_gram1945_run32_eq (box17503_13_gram1945_run40_eq)))))

def box17503_13_gram1945 : Tree 11 := .close 43 0x905250a192519541a041958091804098906292856054607254a16571405182a0612090a87296a2519251213097a8928551a43254954354a14251a94182a095a875a853a851a870a850a8918487a3918384a1a381a081
private theorem box17503_13_gram1945_checked : box17503_13_gram1945.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1943_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1945_run (by decide +kernel)

def box17503_13_gram1943 : Tree 11 := .split 26 0xa251213093a851a4325454a14251a941213051a432549183425193a854a14381a94153a851a851a49184918384a154a1a381a081 8 10 (-20757655685272) box17503_13_gram1944 box17503_13_gram1945
private theorem box17503_13_gram1943_checked : box17503_13_gram1943.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1939_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1943_run box17503_13_gram1943_left_eq box17503_13_gram1943_right_eq box17503_13_gram1944_checked box17503_13_gram1945_checked

def box17503_13_gram1939 : Tree 11 := .split 2 0x93818031 1 10 (144535717181143) box17503_13_gram1940 box17503_13_gram1943
private theorem box17503_13_gram1939_checked : box17503_13_gram1939.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1933_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1939_run box17503_13_gram1939_left_eq box17503_13_gram1939_right_eq box17503_13_gram1940_checked box17503_13_gram1943_checked

def box17503_13_gram1933 : Tree 11 := .split 1 0xa285 1 8 (164169362333132) box17503_13_gram1934 box17503_13_gram1939
private theorem box17503_13_gram1933_checked : box17503_13_gram1933.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1932_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1933_run box17503_13_gram1933_left_eq box17503_13_gram1933_right_eq box17503_13_gram1934_checked box17503_13_gram1939_checked

private def box17503_13_gram1946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1932_right.bind (run row17503Orientation.signs 6 0x54a1938153a851a884a1a381))).map Grid.toRows)
private def box17503_13_gram1946_run0 : Option (Grid 11) := box17503_13_gram1946_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1946_run0_eq : (box17503_13_gram1932_right.bind (run row17503Orientation.signs 6 0x54a1938153a851a884a1a381)) = box17503_13_gram1946_run0 := by decide +kernel

private theorem box17503_13_gram1946_run : box17503_13_gram1932_right.bind (run row17503Orientation.signs 6 0x54a1938153a851a884a1a381) = box17503_13_gram1946_run0 :=
  box17503_13_gram1946_run0_eq

private def box17503_13_gram1946_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1946_run0 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1946_left : Option (Grid 11) := box17503_13_gram1946_leftRows.map Grid.ofRows
private theorem box17503_13_gram1946_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1946_run0 0 0 1 8 (164169362333132) false = box17503_13_gram1946_left := by decide +kernel

private def box17503_13_gram1946_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1946_run0 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1946_right : Option (Grid 11) := box17503_13_gram1946_rightRows.map Grid.ofRows
private theorem box17503_13_gram1946_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1946_run0 0 0 1 8 (164169362333132) true = box17503_13_gram1946_right := by decide +kernel

private def box17503_13_gram1947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1946_left.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8918487a3918384a140a1a381a0818031))).map Grid.toRows)
private def box17503_13_gram1947_run0 : Option (Grid 11) := box17503_13_gram1947_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1947_run0_eq : (box17503_13_gram1946_left.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8918487a3918384a140a1a381a0818031)) = box17503_13_gram1947_run0 := by decide +kernel

private def box17503_13_gram1947_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1947_run0.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8))).map Grid.toRows)
private def box17503_13_gram1947_run8 : Option (Grid 11) := box17503_13_gram1947_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1947_run8_eq : (box17503_13_gram1947_run0.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8)) = box17503_13_gram1947_run8 := by decide +kernel

private def box17503_13_gram1947_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1947_run8.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251923154a06450213032a5938143814081))).map Grid.toRows)
private def box17503_13_gram1947_run16 : Option (Grid 11) := box17503_13_gram1947_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1947_run16_eq : (box17503_13_gram1947_run8.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251923154a06450213032a5938143814081)) = box17503_13_gram1947_run16 := by decide +kernel

private def box17503_13_gram1947_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1947_run16.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251))).map Grid.toRows)
private def box17503_13_gram1947_run24 : Option (Grid 11) := box17503_13_gram1947_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1947_run24_eq : (box17503_13_gram1947_run16.bind (run row17503Orientation.signs 8 0x809490629231403184a0324060a8429686944251)) = box17503_13_gram1947_run24 := by decide +kernel

private def box17503_13_gram1947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1947_run24.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_13_gram1947_run32 : Option (Grid 11) := box17503_13_gram1947_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1947_run32_eq : (box17503_13_gram1947_run24.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_13_gram1947_run32 := by decide +kernel

private theorem box17503_13_gram1947_run : box17503_13_gram1946_left.bind (run row17503Orientation.signs 34 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8918487a3918384a140a1a381a0818031) = box17503_13_gram1947_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8918487a3918384a140a1a381a0818031 box17503_13_gram1947_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8 box17503_13_gram1947_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x809490629231403184a0324060a8429686944251923154a06450213032a5938143814081 box17503_13_gram1947_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x809490629231403184a0324060a8429686944251 box17503_13_gram1947_run24_eq (box17503_13_gram1947_run32_eq))))

def box17503_13_gram1947 : Tree 11 := .close 34 0x809490629231403184a0324060a8429686944251923154a06450213032a59381438140816571a25184a054a075a853a851a850a8918487a3918384a140a1a381a0818031
private theorem box17503_13_gram1947_checked : box17503_13_gram1947.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1946_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1947_run (by decide +kernel)

private def box17503_13_gram1948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1946_right.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031))).map Grid.toRows)
private def box17503_13_gram1948_run0 : Option (Grid 11) := box17503_13_gram1948_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run0_eq : (box17503_13_gram1946_right.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031)) = box17503_13_gram1948_run0 := by decide +kernel

private def box17503_13_gram1948_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1948_run0.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a891843254))).map Grid.toRows)
private def box17503_13_gram1948_run8 : Option (Grid 11) := box17503_13_gram1948_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run8_eq : (box17503_13_gram1948_run0.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a891843254)) = box17503_13_gram1948_run8 := by decide +kernel

private def box17503_13_gram1948_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1948_run8.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251))).map Grid.toRows)
private def box17503_13_gram1948_run16 : Option (Grid 11) := box17503_13_gram1948_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run16_eq : (box17503_13_gram1948_run8.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251)) = box17503_13_gram1948_run16 := by decide +kernel

private def box17503_13_gram1948_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1948_run16.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130))).map Grid.toRows)
private def box17503_13_gram1948_run24 : Option (Grid 11) := box17503_13_gram1948_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run24_eq : (box17503_13_gram1948_run16.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130)) = box17503_13_gram1948_run24 := by decide +kernel

private def box17503_13_gram1948_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1948_run24.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a941923132402130612042963254))).map Grid.toRows)
private def box17503_13_gram1948_run32 : Option (Grid 11) := box17503_13_gram1948_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run32_eq : (box17503_13_gram1948_run24.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a941923132402130612042963254)) = box17503_13_gram1948_run32 := by decide +kernel

private def box17503_13_gram1948_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1948_run32.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a8409860549062))).map Grid.toRows)
private def box17503_13_gram1948_run40 : Option (Grid 11) := box17503_13_gram1948_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run40_eq : (box17503_13_gram1948_run32.bind (run row17503Orientation.signs 8 0xa094a084906240a192519541a0418490a9809580918090a8409860549062)) = box17503_13_gram1948_run40 := by decide +kernel

private def box17503_13_gram1948_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1948_run40.bind (run row17503Orientation.signs 7 0xa094a084906240a192519541a041))).map Grid.toRows)
private def box17503_13_gram1948_run48 : Option (Grid 11) := box17503_13_gram1948_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1948_run48_eq : (box17503_13_gram1948_run40.bind (run row17503Orientation.signs 7 0xa094a084906240a192519541a041)) = box17503_13_gram1948_run48 := by decide +kernel

private theorem box17503_13_gram1948_run : box17503_13_gram1946_right.bind (run row17503Orientation.signs 55 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031) = box17503_13_gram1948_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031 box17503_13_gram1948_run0_eq (run_from_eq row17503Orientation.signs 8 39 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a891843254 box17503_13_gram1948_run8_eq (run_from_eq row17503Orientation.signs 8 31 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251 box17503_13_gram1948_run16_eq (run_from_eq row17503Orientation.signs 8 23 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130 box17503_13_gram1948_run24_eq (run_from_eq row17503Orientation.signs 8 15 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a941923132402130612042963254 box17503_13_gram1948_run32_eq (run_from_eq row17503Orientation.signs 8 7 0xa094a084906240a192519541a0418490a9809580918090a8409860549062 box17503_13_gram1948_run40_eq (box17503_13_gram1948_run48_eq))))))

def box17503_13_gram1948 : Tree 11 := .close 55 0xa094a084906240a192519541a0418490a9809580918090a84098605490626571a94192313240213061204296325460549183657142514051923164502130612093a8325454a14381408165714251a941213075a853a851a850a89184325487a3918384a1a3814381a08142518031
private theorem box17503_13_gram1948_checked : box17503_13_gram1948.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1946_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1948_run (by decide +kernel)

def box17503_13_gram1946 : Tree 11 := .split 6 0x54a1938153a851a884a1a381 1 8 (164169362333132) box17503_13_gram1947 box17503_13_gram1948
private theorem box17503_13_gram1946_checked : box17503_13_gram1946.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1932_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1946_run box17503_13_gram1946_left_eq box17503_13_gram1946_right_eq box17503_13_gram1947_checked box17503_13_gram1948_checked

def box17503_13_gram1932 : Tree 11 := .split 2 0x51a4a041 8 10 (-14568752610478) box17503_13_gram1933 box17503_13_gram1946
theorem box17503_13_gram1932_checked : box17503_13_gram1932.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1918_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1932_run box17503_13_gram1932_left_eq box17503_13_gram1932_right_eq box17503_13_gram1933_checked box17503_13_gram1946_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
