module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_6_gram1214_run : box17503_6_gram1213_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1213_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1213_left

private def box17503_6_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1213_left 0 0 8 10 (-19150761106381) false).map Grid.toRows)
private def box17503_6_gram1214_left : Option (Grid 11) := box17503_6_gram1214_leftRows.map Grid.ofRows
private theorem box17503_6_gram1214_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1213_left 0 0 8 10 (-19150761106381) false = box17503_6_gram1214_left := by decide +kernel

private def box17503_6_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1213_left 0 0 8 10 (-19150761106381) true).map Grid.toRows)
private def box17503_6_gram1214_right : Option (Grid 11) := box17503_6_gram1214_rightRows.map Grid.ofRows
private theorem box17503_6_gram1214_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1213_left 0 0 8 10 (-19150761106381) true = box17503_6_gram1214_right := by decide +kernel

private theorem box17503_6_gram1215_run : box17503_6_gram1214_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram1214_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram1214_left

private def box17503_6_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1214_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1215_left : Option (Grid 11) := box17503_6_gram1215_leftRows.map Grid.ofRows
private theorem box17503_6_gram1215_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1214_left 0 0 1 8 (123295766157314) false = box17503_6_gram1215_left := by decide +kernel

private def box17503_6_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1214_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1215_right : Option (Grid 11) := box17503_6_gram1215_rightRows.map Grid.ofRows
private theorem box17503_6_gram1215_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1214_left 0 0 1 8 (123295766157314) true = box17503_6_gram1215_right := by decide +kernel

private def box17503_6_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1215_left.bind (run row17503Orientation.signs 8 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0a25050a890a4918484a140a1a0818031))).map Grid.toRows)
private def box17503_6_gram1216_run0 : Option (Grid 11) := box17503_6_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1216_run0_eq : (box17503_6_gram1215_left.bind (run row17503Orientation.signs 8 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0a25050a890a4918484a140a1a0818031)) = box17503_6_gram1216_run0 := by decide +kernel

private def box17503_6_gram1216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1216_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0))).map Grid.toRows)
private def box17503_6_gram1216_run8 : Option (Grid 11) := box17503_6_gram1216_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1216_run8_eq : (box17503_6_gram1216_run0.bind (run row17503Orientation.signs 8 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0)) = box17503_6_gram1216_run8 := by decide +kernel

private def box17503_6_gram1216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1216_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403121a0324043104298a2859285403182a042a09580))).map Grid.toRows)
private def box17503_6_gram1216_run16 : Option (Grid 11) := box17503_6_gram1216_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1216_run16_eq : (box17503_6_gram1216_run8.bind (run row17503Orientation.signs 8 0x8094906260329231403121a0324043104298a2859285403182a042a09580)) = box17503_6_gram1216_run16 := by decide +kernel

private def box17503_6_gram1216_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1216_run16.bind (run row17503Orientation.signs 7 0x8094906260329231403121a03240))).map Grid.toRows)
private def box17503_6_gram1216_run24 : Option (Grid 11) := box17503_6_gram1216_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1216_run24_eq : (box17503_6_gram1216_run16.bind (run row17503Orientation.signs 7 0x8094906260329231403121a03240)) = box17503_6_gram1216_run24 := by decide +kernel

private theorem box17503_6_gram1216_run : box17503_6_gram1215_left.bind (run row17503Orientation.signs 31 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0a25050a890a4918484a140a1a0818031) = box17503_6_gram1216_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0a25050a890a4918484a140a1a0818031 box17503_6_gram1216_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0 box17503_6_gram1216_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x8094906260329231403121a0324043104298a2859285403182a042a09580 box17503_6_gram1216_run16_eq (box17503_6_gram1216_run24_eq)))

def box17503_6_gram1216 : Tree 11 := .close 31 0x8094906260329231403121a0324043104298a2859285403182a042a095804310a285918490849381438184a082a0a25050a890a4918484a140a1a0818031
private theorem box17503_6_gram1216_checked : box17503_6_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1215_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1216_run (by decide +kernel)

private def box17503_6_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1215_right.bind (run row17503Orientation.signs 8 0x903151a493819184518384a1a0818031))).map Grid.toRows)
private def box17503_6_gram1217_run0 : Option (Grid 11) := box17503_6_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1217_run0_eq : (box17503_6_gram1215_right.bind (run row17503Orientation.signs 8 0x903151a493819184518384a1a0818031)) = box17503_6_gram1217_run0 := by decide +kernel

private theorem box17503_6_gram1217_run : box17503_6_gram1215_right.bind (run row17503Orientation.signs 8 0x903151a493819184518384a1a0818031) = box17503_6_gram1217_run0 :=
  box17503_6_gram1217_run0_eq

private def box17503_6_gram1217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1217_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1217_left : Option (Grid 11) := box17503_6_gram1217_leftRows.map Grid.ofRows
private theorem box17503_6_gram1217_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1217_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1217_left := by decide +kernel

private def box17503_6_gram1217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1217_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1217_right : Option (Grid 11) := box17503_6_gram1217_rightRows.map Grid.ofRows
private theorem box17503_6_gram1217_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1217_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1217_right := by decide +kernel

private def box17503_6_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1217_left.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184908450a14381a25184a051a840a1a081))).map Grid.toRows)
private def box17503_6_gram1218_run0 : Option (Grid 11) := box17503_6_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1218_run0_eq : (box17503_6_gram1217_left.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184908450a14381a25184a051a840a1a081)) = box17503_6_gram1218_run0 := by decide +kernel

private def box17503_6_gram1218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1218_run0.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184))).map Grid.toRows)
private def box17503_6_gram1218_run8 : Option (Grid 11) := box17503_6_gram1218_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1218_run8_eq : (box17503_6_gram1218_run0.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184)) = box17503_6_gram1218_run8 := by decide +kernel

private def box17503_6_gram1218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1218_run8.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a0))).map Grid.toRows)
private def box17503_6_gram1218_run16 : Option (Grid 11) := box17503_6_gram1218_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1218_run16_eq : (box17503_6_gram1218_run8.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a0)) = box17503_6_gram1218_run16 := by decide +kernel

private def box17503_6_gram1218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1218_run16.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0))).map Grid.toRows)
private def box17503_6_gram1218_run24 : Option (Grid 11) := box17503_6_gram1218_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1218_run24_eq : (box17503_6_gram1218_run16.bind (run row17503Orientation.signs 8 0x8094906260329231321091a421a4a9824298a285924382a042a021a0)) = box17503_6_gram1218_run24 := by decide +kernel

private def box17503_6_gram1218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1218_run24.bind (run row17503Orientation.signs 6 0x8094906260329231321091a4))).map Grid.toRows)
private def box17503_6_gram1218_run32 : Option (Grid 11) := box17503_6_gram1218_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1218_run32_eq : (box17503_6_gram1218_run24.bind (run row17503Orientation.signs 6 0x8094906260329231321091a4)) = box17503_6_gram1218_run32 := by decide +kernel

private theorem box17503_6_gram1218_run : box17503_6_gram1217_left.bind (run row17503Orientation.signs 38 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184908450a14381a25184a051a840a1a081) = box17503_6_gram1218_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184908450a14381a25184a051a840a1a081 box17503_6_gram1218_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184 box17503_6_gram1218_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a0 box17503_6_gram1218_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x8094906260329231321091a421a4a9824298a285924382a042a021a0 box17503_6_gram1218_run24_eq (box17503_6_gram1218_run32_eq))))

def box17503_6_gram1218 : Tree 11 := .close 38 0x8094906260329231321091a421a4a9824298a285924382a042a021a0324032a84298a285928582a0a28582a042a09580a285a981938182a050a89184908450a14381a25184a051a840a1a081
private theorem box17503_6_gram1218_checked : box17503_6_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1217_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1218_run (by decide +kernel)

private def box17503_6_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1217_right.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a0a28582a0958050a850a19381a25151a851a49184908484a154a140a1a041))).map Grid.toRows)
private def box17503_6_gram1219_run0 : Option (Grid 11) := box17503_6_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1219_run0_eq : (box17503_6_gram1217_right.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a0a28582a0958050a850a19381a25151a851a49184908484a154a140a1a041)) = box17503_6_gram1219_run0 := by decide +kernel

private def box17503_6_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1219_run0.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a0a28582a0958050a850a19381a251))).map Grid.toRows)
private def box17503_6_gram1219_run8 : Option (Grid 11) := box17503_6_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1219_run8_eq : (box17503_6_gram1219_run0.bind (run row17503Orientation.signs 8 0xa28582a042a0a28582a0a28582a0958050a850a19381a251)) = box17503_6_gram1219_run8 := by decide +kernel

private def box17503_6_gram1219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1219_run8.bind (run row17503Orientation.signs 4 0xa28582a042a0a285))).map Grid.toRows)
private def box17503_6_gram1219_run16 : Option (Grid 11) := box17503_6_gram1219_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1219_run16_eq : (box17503_6_gram1219_run8.bind (run row17503Orientation.signs 4 0xa28582a042a0a285)) = box17503_6_gram1219_run16 := by decide +kernel

private theorem box17503_6_gram1219_run : box17503_6_gram1217_right.bind (run row17503Orientation.signs 20 0xa28582a042a0a28582a0a28582a0958050a850a19381a25151a851a49184908484a154a140a1a041) = box17503_6_gram1219_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa28582a042a0a28582a0a28582a0958050a850a19381a25151a851a49184908484a154a140a1a041 box17503_6_gram1219_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa28582a042a0a28582a0a28582a0958050a850a19381a251 box17503_6_gram1219_run8_eq (box17503_6_gram1219_run16_eq))

private def box17503_6_gram1219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1219_run16 0 0 8 10 (-31870477412520) false).map Grid.toRows)
private def box17503_6_gram1219_left : Option (Grid 11) := box17503_6_gram1219_leftRows.map Grid.ofRows
private theorem box17503_6_gram1219_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1219_run16 0 0 8 10 (-31870477412520) false = box17503_6_gram1219_left := by decide +kernel

private def box17503_6_gram1219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1219_run16 0 0 8 10 (-31870477412520) true).map Grid.toRows)
private def box17503_6_gram1219_right : Option (Grid 11) := box17503_6_gram1219_rightRows.map Grid.ofRows
private theorem box17503_6_gram1219_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1219_run16 0 0 8 10 (-31870477412520) true = box17503_6_gram1219_right := by decide +kernel

private def box17503_6_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1219_left.bind (run row17503Orientation.signs 5 0x54a153a851a8a285a381))).map Grid.toRows)
private def box17503_6_gram1220_run0 : Option (Grid 11) := box17503_6_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1220_run0_eq : (box17503_6_gram1219_left.bind (run row17503Orientation.signs 5 0x54a153a851a8a285a381)) = box17503_6_gram1220_run0 := by decide +kernel

private theorem box17503_6_gram1220_run : box17503_6_gram1219_left.bind (run row17503Orientation.signs 5 0x54a153a851a8a285a381) = box17503_6_gram1220_run0 :=
  box17503_6_gram1220_run0_eq

private def box17503_6_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1220_run0 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram1220_left : Option (Grid 11) := box17503_6_gram1220_leftRows.map Grid.ofRows
private theorem box17503_6_gram1220_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1220_run0 0 0 1 8 (135617603363148) false = box17503_6_gram1220_left := by decide +kernel

private def box17503_6_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1220_run0 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram1220_right : Option (Grid 11) := box17503_6_gram1220_rightRows.map Grid.ofRows
private theorem box17503_6_gram1220_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1220_run0 0 0 1 8 (135617603363148) true = box17503_6_gram1220_right := by decide +kernel

private def box17503_6_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1220_left.bind (run row17503Orientation.signs 8 0x5094954350929582905254a143819081408184a082a053a851a850a892859184954384a140a1a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram1221_run0 : Option (Grid 11) := box17503_6_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1221_run0_eq : (box17503_6_gram1220_left.bind (run row17503Orientation.signs 8 0x5094954350929582905254a143819081408184a082a053a851a850a892859184954384a140a1a38193814381a0818031)) = box17503_6_gram1221_run0 := by decide +kernel

private def box17503_6_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1221_run0.bind (run row17503Orientation.signs 8 0x5094954350929582905254a143819081408184a082a053a851a850a892859184))).map Grid.toRows)
private def box17503_6_gram1221_run8 : Option (Grid 11) := box17503_6_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1221_run8_eq : (box17503_6_gram1221_run0.bind (run row17503Orientation.signs 8 0x5094954350929582905254a143819081408184a082a053a851a850a892859184)) = box17503_6_gram1221_run8 := by decide +kernel

private def box17503_6_gram1221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1221_run8.bind (run row17503Orientation.signs 8 0x5094954350929582905254a143819081))).map Grid.toRows)
private def box17503_6_gram1221_run16 : Option (Grid 11) := box17503_6_gram1221_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1221_run16_eq : (box17503_6_gram1221_run8.bind (run row17503Orientation.signs 8 0x5094954350929582905254a143819081)) = box17503_6_gram1221_run16 := by decide +kernel

private theorem box17503_6_gram1221_run : box17503_6_gram1220_left.bind (run row17503Orientation.signs 24 0x5094954350929582905254a143819081408184a082a053a851a850a892859184954384a140a1a38193814381a0818031) = box17503_6_gram1221_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x5094954350929582905254a143819081408184a082a053a851a850a892859184954384a140a1a38193814381a0818031 box17503_6_gram1221_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x5094954350929582905254a143819081408184a082a053a851a850a892859184 box17503_6_gram1221_run8_eq (box17503_6_gram1221_run16_eq))

def box17503_6_gram1221 : Tree 11 := .close 24 0x5094954350929582905254a143819081408184a082a053a851a850a892859184954384a140a1a38193814381a0818031
private theorem box17503_6_gram1221_checked : box17503_6_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1220_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1221_run (by decide +kernel)

private def box17503_6_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1220_right.bind (run row17503Orientation.signs 8 0x8094905250a89285954384a19381438140818031))).map Grid.toRows)
private def box17503_6_gram1222_run0 : Option (Grid 11) := box17503_6_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1222_run0_eq : (box17503_6_gram1220_right.bind (run row17503Orientation.signs 8 0x8094905250a89285954384a19381438140818031)) = box17503_6_gram1222_run0 := by decide +kernel

private def box17503_6_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1222_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_6_gram1222_run8 : Option (Grid 11) := box17503_6_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1222_run8_eq : (box17503_6_gram1222_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_6_gram1222_run8 := by decide +kernel

private theorem box17503_6_gram1222_run : box17503_6_gram1220_right.bind (run row17503Orientation.signs 10 0x8094905250a89285954384a19381438140818031) = box17503_6_gram1222_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8094905250a89285954384a19381438140818031 box17503_6_gram1222_run0_eq (box17503_6_gram1222_run8_eq)

def box17503_6_gram1222 : Tree 11 := .close 10 0x8094905250a89285954384a19381438140818031
private theorem box17503_6_gram1222_checked : box17503_6_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1220_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1222_run (by decide +kernel)

def box17503_6_gram1220 : Tree 11 := .split 5 0x54a153a851a8a285a381 1 8 (135617603363148) box17503_6_gram1221 box17503_6_gram1222
private theorem box17503_6_gram1220_checked : box17503_6_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1219_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1220_run box17503_6_gram1220_left_eq box17503_6_gram1220_right_eq box17503_6_gram1221_checked box17503_6_gram1222_checked

private def box17503_6_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1219_right.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a2859285918484a140a1a3814381a08182a0))).map Grid.toRows)
private def box17503_6_gram1223_run0 : Option (Grid 11) := box17503_6_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1223_run0_eq : (box17503_6_gram1219_right.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a2859285918484a140a1a3814381a08182a0)) = box17503_6_gram1223_run0 := by decide +kernel

private def box17503_6_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1223_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a285))).map Grid.toRows)
private def box17503_6_gram1223_run8 : Option (Grid 11) := box17503_6_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1223_run8_eq : (box17503_6_gram1223_run0.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a285)) = box17503_6_gram1223_run8 := by decide +kernel

private def box17503_6_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1223_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a0))).map Grid.toRows)
private def box17503_6_gram1223_run16 : Option (Grid 11) := box17503_6_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1223_run16_eq : (box17503_6_gram1223_run8.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a0)) = box17503_6_gram1223_run16 := by decide +kernel

private def box17503_6_gram1223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1223_run16.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982))).map Grid.toRows)
private def box17503_6_gram1223_run24 : Option (Grid 11) := box17503_6_gram1223_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1223_run24_eq : (box17503_6_gram1223_run16.bind (run row17503Orientation.signs 8 0x409880949052923121a032404298a28591a49543a982)) = box17503_6_gram1223_run24 := by decide +kernel

private def box17503_6_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1223_run24.bind (run row17503Orientation.signs 3 0x409880949052))).map Grid.toRows)
private def box17503_6_gram1223_run32 : Option (Grid 11) := box17503_6_gram1223_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1223_run32_eq : (box17503_6_gram1223_run24.bind (run row17503Orientation.signs 3 0x409880949052)) = box17503_6_gram1223_run32 := by decide +kernel

private theorem box17503_6_gram1223_run : box17503_6_gram1219_right.bind (run row17503Orientation.signs 35 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a2859285918484a140a1a3814381a08182a0) = box17503_6_gram1223_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a2859285918484a140a1a3814381a08182a0 box17503_6_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a285 box17503_6_gram1223_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a0 box17503_6_gram1223_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x409880949052923121a032404298a28591a49543a982 box17503_6_gram1223_run24_eq (box17503_6_gram1223_run32_eq))))

def box17503_6_gram1223 : Tree 11 := .close 35 0x409880949052923121a032404298a28591a49543a982958254a1a98193814381923182a021a03240431053a832a851a850a84298a2859285918484a140a1a3814381a08182a0
private theorem box17503_6_gram1223_checked : box17503_6_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1219_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1223_run (by decide +kernel)

def box17503_6_gram1219 : Tree 11 := .split 20 0xa28582a042a0a28582a0a28582a0958050a850a19381a25151a851a49184908484a154a140a1a041 8 10 (-31870477412520) box17503_6_gram1220 box17503_6_gram1223
private theorem box17503_6_gram1219_checked : box17503_6_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1217_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1219_run box17503_6_gram1219_left_eq box17503_6_gram1219_right_eq box17503_6_gram1220_checked box17503_6_gram1223_checked

def box17503_6_gram1217 : Tree 11 := .split 8 0x903151a493819184518384a1a0818031 1 10 (159067640473903) box17503_6_gram1218 box17503_6_gram1219
private theorem box17503_6_gram1217_checked : box17503_6_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1215_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1217_run box17503_6_gram1217_left_eq box17503_6_gram1217_right_eq box17503_6_gram1218_checked box17503_6_gram1219_checked

def box17503_6_gram1215 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram1216 box17503_6_gram1217
private theorem box17503_6_gram1215_checked : box17503_6_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1214_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1215_run box17503_6_gram1215_left_eq box17503_6_gram1215_right_eq box17503_6_gram1216_checked box17503_6_gram1217_checked

private def box17503_6_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1214_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083))).map Grid.toRows)
private def box17503_6_gram1224_run0 : Option (Grid 11) := box17503_6_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1224_run0_eq : (box17503_6_gram1214_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083)) = box17503_6_gram1224_run0 := by decide +kernel

private theorem box17503_6_gram1224_run : box17503_6_gram1214_right.bind (run row17503Orientation.signs 5 0x84a040a1a081a285a083) = box17503_6_gram1224_run0 :=
  box17503_6_gram1224_run0_eq

private def box17503_6_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1224_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram1224_left : Option (Grid 11) := box17503_6_gram1224_leftRows.map Grid.ofRows
private theorem box17503_6_gram1224_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1224_run0 0 0 1 8 (123295766157314) false = box17503_6_gram1224_left := by decide +kernel

private def box17503_6_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1224_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram1224_right : Option (Grid 11) := box17503_6_gram1224_rightRows.map Grid.ofRows
private theorem box17503_6_gram1224_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1224_run0 0 0 1 8 (123295766157314) true = box17503_6_gram1224_right := by decide +kernel

private def box17503_6_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1224_left.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a041403184a0a1804310a9814381a08140818031))).map Grid.toRows)
private def box17503_6_gram1225_run0 : Option (Grid 11) := box17503_6_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run0_eq : (box17503_6_gram1224_left.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a041403184a0a1804310a9814381a08140818031)) = box17503_6_gram1225_run0 := by decide +kernel

private def box17503_6_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1225_run0.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a0414031))).map Grid.toRows)
private def box17503_6_gram1225_run8 : Option (Grid 11) := box17503_6_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run8_eq : (box17503_6_gram1225_run0.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a0414031)) = box17503_6_gram1225_run8 := by decide +kernel

private def box17503_6_gram1225_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1225_run8.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a04180414031))).map Grid.toRows)
private def box17503_6_gram1225_run16 : Option (Grid 11) := box17503_6_gram1225_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run16_eq : (box17503_6_gram1225_run8.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a04180414031)) = box17503_6_gram1225_run16 := by decide +kernel

private def box17503_6_gram1225_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1225_run16.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3))).map Grid.toRows)
private def box17503_6_gram1225_run24 : Option (Grid 11) := box17503_6_gram1225_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run24_eq : (box17503_6_gram1225_run16.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3)) = box17503_6_gram1225_run24 := by decide +kernel

private def box17503_6_gram1225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1225_run24.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0))).map Grid.toRows)
private def box17503_6_gram1225_run32 : Option (Grid 11) := box17503_6_gram1225_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run32_eq : (box17503_6_gram1225_run24.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0)) = box17503_6_gram1225_run32 := by decide +kernel

private def box17503_6_gram1225_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1225_run32.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a3))).map Grid.toRows)
private def box17503_6_gram1225_run40 : Option (Grid 11) := box17503_6_gram1225_run40Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run40_eq : (box17503_6_gram1225_run32.bind (run row17503Orientation.signs 8 0x93212130321093a821877296918497a387a3)) = box17503_6_gram1225_run40 := by decide +kernel

private def box17503_6_gram1225_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1225_run40.bind (run row17503Orientation.signs 1 0x9321))).map Grid.toRows)
private def box17503_6_gram1225_run48 : Option (Grid 11) := box17503_6_gram1225_run48Rows.map Grid.ofRows
private theorem box17503_6_gram1225_run48_eq : (box17503_6_gram1225_run40.bind (run row17503Orientation.signs 1 0x9321)) = box17503_6_gram1225_run48 := by decide +kernel

private theorem box17503_6_gram1225_run : box17503_6_gram1224_left.bind (run row17503Orientation.signs 49 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a041403184a0a1804310a9814381a08140818031) = box17503_6_gram1225_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a041403184a0a1804310a9814381a08140818031 box17503_6_gram1225_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a0414031 box17503_6_gram1225_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a04180414031 box17503_6_gram1225_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3 box17503_6_gram1225_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0 box17503_6_gram1225_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x93212130321093a821877296918497a387a3 box17503_6_gram1225_run40_eq (box17503_6_gram1225_run48_eq))))))

def box17503_6_gram1225 : Tree 11 := .close 49 0x93212130321093a821877296918497a387a37183a94381439781a3418431923184a0a380a84021304310321093a8918487a3a94393814381a941a341a0418041403184a021a0a180431091844381a041403184a0a1804310a9814381a08140818031
private theorem box17503_6_gram1225_checked : box17503_6_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1224_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1225_run (by decide +kernel)

private def box17503_6_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1224_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_6_gram1226_run0 : Option (Grid 11) := box17503_6_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1226_run0_eq : (box17503_6_gram1224_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_6_gram1226_run0 := by decide +kernel

private theorem box17503_6_gram1226_run : box17503_6_gram1224_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_6_gram1226_run0 :=
  box17503_6_gram1226_run0_eq

private def box17503_6_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1226_run0 0 0 1 10 (159067640473903) false).map Grid.toRows)
private def box17503_6_gram1226_left : Option (Grid 11) := box17503_6_gram1226_leftRows.map Grid.ofRows
private theorem box17503_6_gram1226_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1226_run0 0 0 1 10 (159067640473903) false = box17503_6_gram1226_left := by decide +kernel

private def box17503_6_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1226_run0 0 0 1 10 (159067640473903) true).map Grid.toRows)
private def box17503_6_gram1226_right : Option (Grid 11) := box17503_6_gram1226_rightRows.map Grid.ofRows
private theorem box17503_6_gram1226_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1226_run0 0 0 1 10 (159067640473903) true = box17503_6_gram1226_right := by decide +kernel

private def box17503_6_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1226_left.bind (run row17503Orientation.signs 8 0xa25151a49184438184a054a051a850a840a1a081))).map Grid.toRows)
private def box17503_6_gram1227_run0 : Option (Grid 11) := box17503_6_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1227_run0_eq : (box17503_6_gram1226_left.bind (run row17503Orientation.signs 8 0xa25151a49184438184a054a051a850a840a1a081)) = box17503_6_gram1227_run0 := by decide +kernel

private def box17503_6_gram1227_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1227_run0.bind (run row17503Orientation.signs 2 0xa25151a4))).map Grid.toRows)
private def box17503_6_gram1227_run8 : Option (Grid 11) := box17503_6_gram1227_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1227_run8_eq : (box17503_6_gram1227_run0.bind (run row17503Orientation.signs 2 0xa25151a4)) = box17503_6_gram1227_run8 := by decide +kernel

private theorem box17503_6_gram1227_run : box17503_6_gram1226_left.bind (run row17503Orientation.signs 10 0xa25151a49184438184a054a051a850a840a1a081) = box17503_6_gram1227_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa25151a49184438184a054a051a850a840a1a081 box17503_6_gram1227_run0_eq (box17503_6_gram1227_run8_eq)

private def box17503_6_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1227_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1227_left : Option (Grid 11) := box17503_6_gram1227_leftRows.map Grid.ofRows
private theorem box17503_6_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1227_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1227_left := by decide +kernel

private def box17503_6_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1227_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1227_right : Option (Grid 11) := box17503_6_gram1227_rightRows.map Grid.ofRows
private theorem box17503_6_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1227_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1227_right := by decide +kernel

private def box17503_6_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1227_left.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a042a032a0a28582a0a285a381938182a0))).map Grid.toRows)
private def box17503_6_gram1228_run0 : Option (Grid 11) := box17503_6_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1228_run0_eq : (box17503_6_gram1227_left.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a042a032a0a28582a0a285a381938182a0)) = box17503_6_gram1228_run0 := by decide +kernel

private def box17503_6_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1228_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a0))).map Grid.toRows)
private def box17503_6_gram1228_run8 : Option (Grid 11) := box17503_6_gram1228_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1228_run8_eq : (box17503_6_gram1228_run0.bind (run row17503Orientation.signs 8 0x809490626032923121a032404298a285923182a0)) = box17503_6_gram1228_run8 := by decide +kernel

private def box17503_6_gram1228_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1228_run8.bind (run row17503Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box17503_6_gram1228_run16 : Option (Grid 11) := box17503_6_gram1228_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1228_run16_eq : (box17503_6_gram1228_run8.bind (run row17503Orientation.signs 2 0x80949062)) = box17503_6_gram1228_run16 := by decide +kernel

private theorem box17503_6_gram1228_run : box17503_6_gram1227_left.bind (run row17503Orientation.signs 18 0x809490626032923121a032404298a285923182a042a032a0a28582a0a285a381938182a0) = box17503_6_gram1228_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x809490626032923121a032404298a285923182a042a032a0a28582a0a285a381938182a0 box17503_6_gram1228_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x809490626032923121a032404298a285923182a0 box17503_6_gram1228_run8_eq (box17503_6_gram1228_run16_eq))

def box17503_6_gram1228 : Tree 11 := .close 18 0x809490626032923121a032404298a285923182a042a032a0a28582a0a285a381938182a0
private theorem box17503_6_gram1228_checked : box17503_6_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1227_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1228_run (by decide +kernel)

private def box17503_6_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1227_right.bind (run row17503Orientation.signs 8 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a31095a850a84398a2859184a981a08184a0))).map Grid.toRows)
private def box17503_6_gram1229_run0 : Option (Grid 11) := box17503_6_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1229_run0_eq : (box17503_6_gram1227_right.bind (run row17503Orientation.signs 8 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a31095a850a84398a2859184a981a08184a0)) = box17503_6_gram1229_run0 := by decide +kernel

private def box17503_6_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1229_run0.bind (run row17503Orientation.signs 8 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a310))).map Grid.toRows)
private def box17503_6_gram1229_run8 : Option (Grid 11) := box17503_6_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1229_run8_eq : (box17503_6_gram1229_run0.bind (run row17503Orientation.signs 8 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a310)) = box17503_6_gram1229_run8 := by decide +kernel

private def box17503_6_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1229_run8.bind (run row17503Orientation.signs 8 0x431040989076605465929062978195819231403154a032a021304310321070a843989184))).map Grid.toRows)
private def box17503_6_gram1229_run16 : Option (Grid 11) := box17503_6_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1229_run16_eq : (box17503_6_gram1229_run8.bind (run row17503Orientation.signs 8 0x431040989076605465929062978195819231403154a032a021304310321070a843989184)) = box17503_6_gram1229_run16 := by decide +kernel

private def box17503_6_gram1229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1229_run16.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958192314031))).map Grid.toRows)
private def box17503_6_gram1229_run24 : Option (Grid 11) := box17503_6_gram1229_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1229_run24_eq : (box17503_6_gram1229_run16.bind (run row17503Orientation.signs 8 0x4310409890766054659290629781958192314031)) = box17503_6_gram1229_run24 := by decide +kernel

private def box17503_6_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1229_run24.bind (run row17503Orientation.signs 2 0x43104098))).map Grid.toRows)
private def box17503_6_gram1229_run32 : Option (Grid 11) := box17503_6_gram1229_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1229_run32_eq : (box17503_6_gram1229_run24.bind (run row17503Orientation.signs 2 0x43104098)) = box17503_6_gram1229_run32 := by decide +kernel

private theorem box17503_6_gram1229_run : box17503_6_gram1227_right.bind (run row17503Orientation.signs 34 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a31095a850a84398a2859184a981a08184a0) = box17503_6_gram1229_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a31095a850a84398a2859184a981a08184a0 box17503_6_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a310 box17503_6_gram1229_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x431040989076605465929062978195819231403154a032a021304310321070a843989184 box17503_6_gram1229_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x4310409890766054659290629781958192314031 box17503_6_gram1229_run24_eq (box17503_6_gram1229_run32_eq))))

def box17503_6_gram1229 : Tree 11 := .close 34 0x431040989076605465929062978195819231403154a032a021304310321070a84398918487a39381a251403184a021a0a380a31095a850a84398a2859184a981a08184a0
private theorem box17503_6_gram1229_checked : box17503_6_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1227_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1229_run (by decide +kernel)

def box17503_6_gram1227 : Tree 11 := .split 10 0xa25151a49184438184a054a051a850a840a1a081 8 10 (-6431044800243) box17503_6_gram1228 box17503_6_gram1229
private theorem box17503_6_gram1227_checked : box17503_6_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1226_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1227_run box17503_6_gram1227_left_eq box17503_6_gram1227_right_eq box17503_6_gram1228_checked box17503_6_gram1229_checked

private def box17503_6_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1226_right.bind (run row17503Orientation.signs 8 0x82a09381a25151a49184438184a054a0431051a850a840a1a041))).map Grid.toRows)
private def box17503_6_gram1230_run0 : Option (Grid 11) := box17503_6_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1230_run0_eq : (box17503_6_gram1226_right.bind (run row17503Orientation.signs 8 0x82a09381a25151a49184438184a054a0431051a850a840a1a041)) = box17503_6_gram1230_run0 := by decide +kernel

private def box17503_6_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1230_run0.bind (run row17503Orientation.signs 5 0x82a09381a25151a49184))).map Grid.toRows)
private def box17503_6_gram1230_run8 : Option (Grid 11) := box17503_6_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1230_run8_eq : (box17503_6_gram1230_run0.bind (run row17503Orientation.signs 5 0x82a09381a25151a49184)) = box17503_6_gram1230_run8 := by decide +kernel

private theorem box17503_6_gram1230_run : box17503_6_gram1226_right.bind (run row17503Orientation.signs 13 0x82a09381a25151a49184438184a054a0431051a850a840a1a041) = box17503_6_gram1230_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x82a09381a25151a49184438184a054a0431051a850a840a1a041 box17503_6_gram1230_run0_eq (box17503_6_gram1230_run8_eq)

private def box17503_6_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1230_run8 0 0 8 10 (-6431044800243) false).map Grid.toRows)
private def box17503_6_gram1230_left : Option (Grid 11) := box17503_6_gram1230_leftRows.map Grid.ofRows
private theorem box17503_6_gram1230_left_eq : splitChild? row17503Orientation.signs box17503_6_gram1230_run8 0 0 8 10 (-6431044800243) false = box17503_6_gram1230_left := by decide +kernel

private def box17503_6_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram1230_run8 0 0 8 10 (-6431044800243) true).map Grid.toRows)
private def box17503_6_gram1230_right : Option (Grid 11) := box17503_6_gram1230_rightRows.map Grid.ofRows
private theorem box17503_6_gram1230_right_eq : splitChild? row17503Orientation.signs box17503_6_gram1230_run8 0 0 8 10 (-6431044800243) true = box17503_6_gram1230_right := by decide +kernel

private def box17503_6_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1230_left.bind (run row17503Orientation.signs 8 0x8094906290526032923121a032404298a2859582923182a042a021a032a850a8a28550a182a051a8a285))).map Grid.toRows)
private def box17503_6_gram1231_run0 : Option (Grid 11) := box17503_6_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1231_run0_eq : (box17503_6_gram1230_left.bind (run row17503Orientation.signs 8 0x8094906290526032923121a032404298a2859582923182a042a021a032a850a8a28550a182a051a8a285)) = box17503_6_gram1231_run0 := by decide +kernel

private def box17503_6_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1231_run0.bind (run row17503Orientation.signs 8 0x8094906290526032923121a032404298a2859582923182a042a0))).map Grid.toRows)
private def box17503_6_gram1231_run8 : Option (Grid 11) := box17503_6_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1231_run8_eq : (box17503_6_gram1231_run0.bind (run row17503Orientation.signs 8 0x8094906290526032923121a032404298a2859582923182a042a0)) = box17503_6_gram1231_run8 := by decide +kernel

private def box17503_6_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1231_run8.bind (run row17503Orientation.signs 5 0x80949062905260329231))).map Grid.toRows)
private def box17503_6_gram1231_run16 : Option (Grid 11) := box17503_6_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1231_run16_eq : (box17503_6_gram1231_run8.bind (run row17503Orientation.signs 5 0x80949062905260329231)) = box17503_6_gram1231_run16 := by decide +kernel

private theorem box17503_6_gram1231_run : box17503_6_gram1230_left.bind (run row17503Orientation.signs 21 0x8094906290526032923121a032404298a2859582923182a042a021a032a850a8a28550a182a051a8a285) = box17503_6_gram1231_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x8094906290526032923121a032404298a2859582923182a042a021a032a850a8a28550a182a051a8a285 box17503_6_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x8094906290526032923121a032404298a2859582923182a042a0 box17503_6_gram1231_run8_eq (box17503_6_gram1231_run16_eq))

def box17503_6_gram1231 : Tree 11 := .close 21 0x8094906290526032923121a032404298a2859582923182a042a021a032a850a8a28550a182a051a8a285
private theorem box17503_6_gram1231_checked : box17503_6_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1230_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1231_run (by decide +kernel)

private def box17503_6_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1230_right.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380a310431051a8a285918440a1a08184a0))).map Grid.toRows)
private def box17503_6_gram1232_run0 : Option (Grid 11) := box17503_6_gram1232_run0Rows.map Grid.ofRows
private theorem box17503_6_gram1232_run0_eq : (box17503_6_gram1230_right.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380a310431051a8a285918440a1a08184a0)) = box17503_6_gram1232_run0 := by decide +kernel

private def box17503_6_gram1232_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1232_run0.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380))).map Grid.toRows)
private def box17503_6_gram1232_run8 : Option (Grid 11) := box17503_6_gram1232_run8Rows.map Grid.ofRows
private theorem box17503_6_gram1232_run8_eq : (box17503_6_gram1232_run0.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380)) = box17503_6_gram1232_run8 := by decide +kernel

private def box17503_6_gram1232_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1232_run8.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8))).map Grid.toRows)
private def box17503_6_gram1232_run16 : Option (Grid 11) := box17503_6_gram1232_run16Rows.map Grid.ofRows
private theorem box17503_6_gram1232_run16_eq : (box17503_6_gram1232_run8.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8)) = box17503_6_gram1232_run16 := by decide +kernel

private def box17503_6_gram1232_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1232_run16.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392))).map Grid.toRows)
private def box17503_6_gram1232_run24 : Option (Grid 11) := box17503_6_gram1232_run24Rows.map Grid.ofRows
private theorem box17503_6_gram1232_run24_eq : (box17503_6_gram1232_run16.bind (run row17503Orientation.signs 8 0x927197617261723121306120321061982193607386926392)) = box17503_6_gram1232_run24 := by decide +kernel

private def box17503_6_gram1232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram1232_run24.bind (run row17503Orientation.signs 4 0x9271976172617231))).map Grid.toRows)
private def box17503_6_gram1232_run32 : Option (Grid 11) := box17503_6_gram1232_run32Rows.map Grid.ofRows
private theorem box17503_6_gram1232_run32_eq : (box17503_6_gram1232_run24.bind (run row17503Orientation.signs 4 0x9271976172617231)) = box17503_6_gram1232_run32 := by decide +kernel

private theorem box17503_6_gram1232_run : box17503_6_gram1230_right.bind (run row17503Orientation.signs 36 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380a310431051a8a285918440a1a08184a0) = box17503_6_gram1232_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380a310431051a8a285918440a1a08184a0 box17503_6_gram1232_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380 box17503_6_gram1232_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8 box17503_6_gram1232_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x927197617261723121306120321061982193607386926392 box17503_6_gram1232_run24_eq (box17503_6_gram1232_run32_eq))))

def box17503_6_gram1232 : Tree 11 := .close 36 0x927197617261723121306120321061982193607386926392923132a02130328582a093a853a870a8918487a3a9439381a251a94184a0a380a310431051a8a285918440a1a08184a0
private theorem box17503_6_gram1232_checked : box17503_6_gram1232.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1230_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram1232_run (by decide +kernel)

def box17503_6_gram1230 : Tree 11 := .split 13 0x82a09381a25151a49184438184a054a0431051a850a840a1a041 8 10 (-6431044800243) box17503_6_gram1231 box17503_6_gram1232
private theorem box17503_6_gram1230_checked : box17503_6_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1226_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1230_run box17503_6_gram1230_left_eq box17503_6_gram1230_right_eq box17503_6_gram1231_checked box17503_6_gram1232_checked

def box17503_6_gram1226 : Tree 11 := .split 2 0xa0818031 1 10 (159067640473903) box17503_6_gram1227 box17503_6_gram1230
private theorem box17503_6_gram1226_checked : box17503_6_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1224_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1226_run box17503_6_gram1226_left_eq box17503_6_gram1226_right_eq box17503_6_gram1227_checked box17503_6_gram1230_checked

def box17503_6_gram1224 : Tree 11 := .split 5 0x84a040a1a081a285a083 1 8 (123295766157314) box17503_6_gram1225 box17503_6_gram1226
private theorem box17503_6_gram1224_checked : box17503_6_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1214_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1224_run box17503_6_gram1224_left_eq box17503_6_gram1224_right_eq box17503_6_gram1225_checked box17503_6_gram1226_checked

def box17503_6_gram1214 : Tree 11 := .split 0 0x0 8 10 (-19150761106381) box17503_6_gram1215 box17503_6_gram1224
theorem box17503_6_gram1214_checked : box17503_6_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram1213_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram1214_run box17503_6_gram1214_left_eq box17503_6_gram1214_right_eq box17503_6_gram1215_checked box17503_6_gram1224_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
