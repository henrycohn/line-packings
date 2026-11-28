module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1126_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371))).map Grid.toRows)
private def box17503_8_gram1144_run0 : Option (Grid 11) := box17503_8_gram1144_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1144_run0_eq : (box17503_8_gram1126_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371)) = box17503_8_gram1144_run0 := by decide +kernel

private theorem box17503_8_gram1144_run : box17503_8_gram1126_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371) = box17503_8_gram1144_run0 :=
  box17503_8_gram1144_run0_eq

private def box17503_8_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1144_run0 0 0 8 10 (-59235188271883) false).map Grid.toRows)
private def box17503_8_gram1144_left : Option (Grid 11) := box17503_8_gram1144_leftRows.map Grid.ofRows
private theorem box17503_8_gram1144_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1144_run0 0 0 8 10 (-59235188271883) false = box17503_8_gram1144_left := by decide +kernel

private def box17503_8_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1144_run0 0 0 8 10 (-59235188271883) true).map Grid.toRows)
private def box17503_8_gram1144_right : Option (Grid 11) := box17503_8_gram1144_rightRows.map Grid.ofRows
private theorem box17503_8_gram1144_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1144_run0 0 0 8 10 (-59235188271883) true = box17503_8_gram1144_right := by decide +kernel

private def box17503_8_gram1145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1144_left.bind (run row17503Orientation.signs 8 0x9543903193a854a14381a94153a891a851a8))).map Grid.toRows)
private def box17503_8_gram1145_run0 : Option (Grid 11) := box17503_8_gram1145_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1145_run0_eq : (box17503_8_gram1144_left.bind (run row17503Orientation.signs 8 0x9543903193a854a14381a94153a891a851a8)) = box17503_8_gram1145_run0 := by decide +kernel

private def box17503_8_gram1145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1145_run0.bind (run row17503Orientation.signs 1 0x9543))).map Grid.toRows)
private def box17503_8_gram1145_run8 : Option (Grid 11) := box17503_8_gram1145_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1145_run8_eq : (box17503_8_gram1145_run0.bind (run row17503Orientation.signs 1 0x9543)) = box17503_8_gram1145_run8 := by decide +kernel

private theorem box17503_8_gram1145_run : box17503_8_gram1144_left.bind (run row17503Orientation.signs 9 0x9543903193a854a14381a94153a891a851a8) = box17503_8_gram1145_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x9543903193a854a14381a94153a891a851a8 box17503_8_gram1145_run0_eq (box17503_8_gram1145_run8_eq)

private def box17503_8_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1145_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1145_left : Option (Grid 11) := box17503_8_gram1145_leftRows.map Grid.ofRows
private theorem box17503_8_gram1145_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1145_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1145_left := by decide +kernel

private def box17503_8_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1145_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1145_right : Option (Grid 11) := box17503_8_gram1145_rightRows.map Grid.ofRows
private theorem box17503_8_gram1145_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1145_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1145_right := by decide +kernel

private def box17503_8_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1145_left.bind (run row17503Orientation.signs 8 0xa94395a893a8a94393a8a943438184a1a3818031))).map Grid.toRows)
private def box17503_8_gram1146_run0 : Option (Grid 11) := box17503_8_gram1146_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1146_run0_eq : (box17503_8_gram1145_left.bind (run row17503Orientation.signs 8 0xa94395a893a8a94393a8a943438184a1a3818031)) = box17503_8_gram1146_run0 := by decide +kernel

private def box17503_8_gram1146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1146_run0.bind (run row17503Orientation.signs 2 0xa94395a8))).map Grid.toRows)
private def box17503_8_gram1146_run8 : Option (Grid 11) := box17503_8_gram1146_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1146_run8_eq : (box17503_8_gram1146_run0.bind (run row17503Orientation.signs 2 0xa94395a8)) = box17503_8_gram1146_run8 := by decide +kernel

private theorem box17503_8_gram1146_run : box17503_8_gram1145_left.bind (run row17503Orientation.signs 10 0xa94395a893a8a94393a8a943438184a1a3818031) = box17503_8_gram1146_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa94395a893a8a94393a8a943438184a1a3818031 box17503_8_gram1146_run0_eq (box17503_8_gram1146_run8_eq)

private def box17503_8_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1146_run8 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1146_left : Option (Grid 11) := box17503_8_gram1146_leftRows.map Grid.ofRows
private theorem box17503_8_gram1146_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1146_run8 0 0 1 10 (141283702193771) false = box17503_8_gram1146_left := by decide +kernel

private def box17503_8_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1146_run8 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1146_right : Option (Grid 11) := box17503_8_gram1146_rightRows.map Grid.ofRows
private theorem box17503_8_gram1146_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1146_run8 0 0 1 10 (141283702193771) true = box17503_8_gram1146_right := by decide +kernel

private def box17503_8_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1146_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295a943504384a192a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1147_run0 : Option (Grid 11) := box17503_8_gram1147_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run0_eq : (box17503_8_gram1146_left.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295a943504384a192a140a1a381a081a251)) = box17503_8_gram1147_run0 := by decide +kernel

private def box17503_8_gram1147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1147_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295))).map Grid.toRows)
private def box17503_8_gram1147_run8 : Option (Grid 11) := box17503_8_gram1147_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run8_eq : (box17503_8_gram1147_run0.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295)) = box17503_8_gram1147_run8 := by decide +kernel

private def box17503_8_gram1147_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1147_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a1))).map Grid.toRows)
private def box17503_8_gram1147_run16 : Option (Grid 11) := box17503_8_gram1147_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run16_eq : (box17503_8_gram1147_run8.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a1)) = box17503_8_gram1147_run16 := by decide +kernel

private def box17503_8_gram1147_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1147_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a251))).map Grid.toRows)
private def box17503_8_gram1147_run24 : Option (Grid 11) := box17503_8_gram1147_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run24_eq : (box17503_8_gram1147_run16.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a251)) = box17503_8_gram1147_run24 := by decide +kernel

private def box17503_8_gram1147_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1147_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a8))).map Grid.toRows)
private def box17503_8_gram1147_run32 : Option (Grid 11) := box17503_8_gram1147_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run32_eq : (box17503_8_gram1147_run24.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a8)) = box17503_8_gram1147_run32 := by decide +kernel

private def box17503_8_gram1147_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1147_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a251))).map Grid.toRows)
private def box17503_8_gram1147_run40 : Option (Grid 11) := box17503_8_gram1147_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run40_eq : (box17503_8_gram1147_run32.bind (run row17503Orientation.signs 8 0x84208410421082a921a9409882a5a285905292a1a251)) = box17503_8_gram1147_run40 := by decide +kernel

private def box17503_8_gram1147_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1147_run40.bind (run row17503Orientation.signs 3 0x842084104210))).map Grid.toRows)
private def box17503_8_gram1147_run48 : Option (Grid 11) := box17503_8_gram1147_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1147_run48_eq : (box17503_8_gram1147_run40.bind (run row17503Orientation.signs 3 0x842084104210)) = box17503_8_gram1147_run48 := by decide +kernel

private theorem box17503_8_gram1147_run : box17503_8_gram1146_left.bind (run row17503Orientation.signs 51 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295a943504384a192a140a1a381a081a251) = box17503_8_gram1147_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295a943504384a192a140a1a381a081a251 box17503_8_gram1147_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295 box17503_8_gram1147_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a1 box17503_8_gram1147_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a251 box17503_8_gram1147_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a8 box17503_8_gram1147_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x84208410421082a921a9409882a5a285905292a1a251 box17503_8_gram1147_run40_eq (box17503_8_gram1147_run48_eq))))))

def box17503_8_gram1147 : Tree 11 := .close 51 0x84208410421082a921a9409882a5a285905292a1a2514251a9415021918091302130321095a832a88295a285a9439043905292a1a25182a021a095a893a88295a285a94354a192a14381a25121a093a851a850a88295a943504384a192a140a1a381a081a251
private theorem box17503_8_gram1147_checked : box17503_8_gram1147.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1146_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1147_run (by decide +kernel)

private def box17503_8_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1146_right.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a850a851a4a943504384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1148_run0 : Option (Grid 11) := box17503_8_gram1148_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1148_run0_eq : (box17503_8_gram1146_right.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a850a851a4a943504384a140a1a381a081)) = box17503_8_gram1148_run0 := by decide +kernel

private def box17503_8_gram1148_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1148_run0.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a8))).map Grid.toRows)
private def box17503_8_gram1148_run8 : Option (Grid 11) := box17503_8_gram1148_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1148_run8_eq : (box17503_8_gram1148_run0.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a8)) = box17503_8_gram1148_run8 := by decide +kernel

private def box17503_8_gram1148_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1148_run8.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a8))).map Grid.toRows)
private def box17503_8_gram1148_run16 : Option (Grid 11) := box17503_8_gram1148_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1148_run16_eq : (box17503_8_gram1148_run8.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a8)) = box17503_8_gram1148_run16 := by decide +kernel

private def box17503_8_gram1148_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1148_run16.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4))).map Grid.toRows)
private def box17503_8_gram1148_run24 : Option (Grid 11) := box17503_8_gram1148_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1148_run24_eq : (box17503_8_gram1148_run16.bind (run row17503Orientation.signs 8 0xa921a280918091302130321082a932a882a58295a28591a4)) = box17503_8_gram1148_run24 := by decide +kernel

private def box17503_8_gram1148_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1148_run24.bind (run row17503Orientation.signs 4 0xa921a28091809130))).map Grid.toRows)
private def box17503_8_gram1148_run32 : Option (Grid 11) := box17503_8_gram1148_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1148_run32_eq : (box17503_8_gram1148_run24.bind (run row17503Orientation.signs 4 0xa921a28091809130)) = box17503_8_gram1148_run32 := by decide +kernel

private theorem box17503_8_gram1148_run : box17503_8_gram1146_right.bind (run row17503Orientation.signs 36 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a850a851a4a943504384a140a1a381a081) = box17503_8_gram1148_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a850a851a4a943504384a140a1a381a081 box17503_8_gram1148_run0_eq (run_from_eq row17503Orientation.signs 8 20 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a8 box17503_8_gram1148_run8_eq (run_from_eq row17503Orientation.signs 8 12 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a8 box17503_8_gram1148_run16_eq (run_from_eq row17503Orientation.signs 8 4 0xa921a280918091302130321082a932a882a58295a28591a4 box17503_8_gram1148_run24_eq (box17503_8_gram1148_run32_eq))))

def box17503_8_gram1148 : Tree 11 := .close 36 0xa921a280918091302130321082a932a882a58295a28591a4905292a19081a2512130321095a832a88295a94392a14381a251215095a851a850a851a4a943504384a140a1a381a081
private theorem box17503_8_gram1148_checked : box17503_8_gram1148.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1146_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1148_run (by decide +kernel)

def box17503_8_gram1146 : Tree 11 := .split 10 0xa94395a893a8a94393a8a943438184a1a3818031 1 10 (141283702193771) box17503_8_gram1147 box17503_8_gram1148
private theorem box17503_8_gram1146_checked : box17503_8_gram1146.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1145_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1146_run box17503_8_gram1146_left_eq box17503_8_gram1146_right_eq box17503_8_gram1147_checked box17503_8_gram1148_checked

private def box17503_8_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1145_right.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941215091a851a850a850a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1149_run0 : Option (Grid 11) := box17503_8_gram1149_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1149_run0_eq : (box17503_8_gram1145_right.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941215091a851a850a850a1a381a0818031)) = box17503_8_gram1149_run0 := by decide +kernel

private def box17503_8_gram1149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1149_run0.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941))).map Grid.toRows)
private def box17503_8_gram1149_run8 : Option (Grid 11) := box17503_8_gram1149_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1149_run8_eq : (box17503_8_gram1149_run0.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941)) = box17503_8_gram1149_run8 := by decide +kernel

private def box17503_8_gram1149_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1149_run8.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a2512130))).map Grid.toRows)
private def box17503_8_gram1149_run16 : Option (Grid 11) := box17503_8_gram1149_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1149_run16_eq : (box17503_8_gram1149_run8.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a2512130)) = box17503_8_gram1149_run16 := by decide +kernel

private def box17503_8_gram1149_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1149_run16.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a2515021))).map Grid.toRows)
private def box17503_8_gram1149_run24 : Option (Grid 11) := box17503_8_gram1149_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1149_run24_eq : (box17503_8_gram1149_run16.bind (run row17503Orientation.signs 8 0xa291a251a941918091302130321032a882a5a285905292a1a2515021)) = box17503_8_gram1149_run24 := by decide +kernel

private def box17503_8_gram1149_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1149_run24.bind (run row17503Orientation.signs 6 0xa291a251a941918091302130))).map Grid.toRows)
private def box17503_8_gram1149_run32 : Option (Grid 11) := box17503_8_gram1149_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1149_run32_eq : (box17503_8_gram1149_run24.bind (run row17503Orientation.signs 6 0xa291a251a941918091302130)) = box17503_8_gram1149_run32 := by decide +kernel

private theorem box17503_8_gram1149_run : box17503_8_gram1145_right.bind (run row17503Orientation.signs 38 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941215091a851a850a850a1a381a0818031) = box17503_8_gram1149_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941215091a851a850a850a1a381a0818031 box17503_8_gram1149_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941 box17503_8_gram1149_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a2512130 box17503_8_gram1149_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a251a941918091302130321032a882a5a285905292a1a2515021 box17503_8_gram1149_run24_eq (box17503_8_gram1149_run32_eq))))

def box17503_8_gram1149 : Tree 11 := .close 38 0xa291a251a941918091302130321032a882a5a285905292a1a25150212130321032a882a5829592a1a251213032a88295928595a893a882a5a251a941215091a851a850a850a1a381a0818031
private theorem box17503_8_gram1149_checked : box17503_8_gram1149.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1145_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1149_run (by decide +kernel)

def box17503_8_gram1145 : Tree 11 := .split 9 0x9543903193a854a14381a94153a891a851a8 1 8 (185849149819938) box17503_8_gram1146 box17503_8_gram1149
private theorem box17503_8_gram1145_checked : box17503_8_gram1145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1144_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1145_run box17503_8_gram1145_left_eq box17503_8_gram1145_right_eq box17503_8_gram1146_checked box17503_8_gram1149_checked

private def box17503_8_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1144_right.bind (run row17503Orientation.signs 2 0xa9419031))).map Grid.toRows)
private def box17503_8_gram1150_run0 : Option (Grid 11) := box17503_8_gram1150_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1150_run0_eq : (box17503_8_gram1144_right.bind (run row17503Orientation.signs 2 0xa9419031)) = box17503_8_gram1150_run0 := by decide +kernel

private theorem box17503_8_gram1150_run : box17503_8_gram1144_right.bind (run row17503Orientation.signs 2 0xa9419031) = box17503_8_gram1150_run0 :=
  box17503_8_gram1150_run0_eq

private def box17503_8_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1150_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1150_left : Option (Grid 11) := box17503_8_gram1150_leftRows.map Grid.ofRows
private theorem box17503_8_gram1150_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1150_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1150_left := by decide +kernel

private def box17503_8_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1150_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1150_right : Option (Grid 11) := box17503_8_gram1150_rightRows.map Grid.ofRows
private theorem box17503_8_gram1150_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1150_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1150_right := by decide +kernel

private def box17503_8_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1150_left.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a853a851a850a884a150a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1151_run0 : Option (Grid 11) := box17503_8_gram1151_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1151_run0_eq : (box17503_8_gram1150_left.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a853a851a850a884a150a1a381a0818031)) = box17503_8_gram1151_run0 := by decide +kernel

private def box17503_8_gram1151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1151_run0.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a8))).map Grid.toRows)
private def box17503_8_gram1151_run8 : Option (Grid 11) := box17503_8_gram1151_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1151_run8_eq : (box17503_8_gram1151_run0.bind (run row17503Orientation.signs 8 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a8)) = box17503_8_gram1151_run8 := by decide +kernel

private def box17503_8_gram1151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1151_run8.bind (run row17503Orientation.signs 7 0x905295a89285a94395a893a8a943))).map Grid.toRows)
private def box17503_8_gram1151_run16 : Option (Grid 11) := box17503_8_gram1151_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1151_run16_eq : (box17503_8_gram1151_run8.bind (run row17503Orientation.signs 7 0x905295a89285a94395a893a8a943)) = box17503_8_gram1151_run16 := by decide +kernel

private theorem box17503_8_gram1151_run : box17503_8_gram1150_left.bind (run row17503Orientation.signs 23 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a853a851a850a884a150a1a381a0818031) = box17503_8_gram1151_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a853a851a850a884a150a1a381a0818031 box17503_8_gram1151_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a8 box17503_8_gram1151_run8_eq (box17503_8_gram1151_run16_eq))

private def box17503_8_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1151_run16 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1151_left : Option (Grid 11) := box17503_8_gram1151_leftRows.map Grid.ofRows
private theorem box17503_8_gram1151_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1151_run16 0 0 1 10 (141283702193771) false = box17503_8_gram1151_left := by decide +kernel

private def box17503_8_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1151_run16 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1151_right : Option (Grid 11) := box17503_8_gram1151_rightRows.map Grid.ofRows
private theorem box17503_8_gram1151_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1151_run16 0 0 1 10 (141283702193771) true = box17503_8_gram1151_right := by decide +kernel

private def box17503_8_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1151_left.bind (run row17503Orientation.signs 8 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1152_run0 : Option (Grid 11) := box17503_8_gram1152_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1152_run0_eq : (box17503_8_gram1151_left.bind (run row17503Orientation.signs 8 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a851a850a8a94384a140a1a381a081a251)) = box17503_8_gram1152_run0 := by decide +kernel

private def box17503_8_gram1152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1152_run0.bind (run row17503Orientation.signs 8 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a8))).map Grid.toRows)
private def box17503_8_gram1152_run8 : Option (Grid 11) := box17503_8_gram1152_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1152_run8_eq : (box17503_8_gram1152_run0.bind (run row17503Orientation.signs 8 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a8)) = box17503_8_gram1152_run8 := by decide +kernel

private def box17503_8_gram1152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1152_run8.bind (run row17503Orientation.signs 8 0x809440939052504240a14251a04195a893a84298409882959285))).map Grid.toRows)
private def box17503_8_gram1152_run16 : Option (Grid 11) := box17503_8_gram1152_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1152_run16_eq : (box17503_8_gram1152_run8.bind (run row17503Orientation.signs 8 0x809440939052504240a14251a04195a893a84298409882959285)) = box17503_8_gram1152_run16 := by decide +kernel

private def box17503_8_gram1152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1152_run16.bind (run row17503Orientation.signs 5 0x809440939052504240a1))).map Grid.toRows)
private def box17503_8_gram1152_run24 : Option (Grid 11) := box17503_8_gram1152_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1152_run24_eq : (box17503_8_gram1152_run16.bind (run row17503Orientation.signs 5 0x809440939052504240a1)) = box17503_8_gram1152_run24 := by decide +kernel

private theorem box17503_8_gram1152_run : box17503_8_gram1151_left.bind (run row17503Orientation.signs 29 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a851a850a8a94384a140a1a381a081a251) = box17503_8_gram1152_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a851a850a8a94384a140a1a381a081a251 box17503_8_gram1152_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a8 box17503_8_gram1152_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809440939052504240a14251a04195a893a84298409882959285 box17503_8_gram1152_run16_eq (box17503_8_gram1152_run24_eq)))

def box17503_8_gram1152 : Tree 11 := .close 29 0x809440939052504240a14251a04195a893a84298409882959285a943905254a1438182a0849095a893a851a850a8a94384a140a1a381a081a251
private theorem box17503_8_gram1152_checked : box17503_8_gram1152.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1151_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1152_run (by decide +kernel)

private def box17503_8_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1151_right.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a095a893a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_8_gram1153_run0 : Option (Grid 11) := box17503_8_gram1153_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1153_run0_eq : (box17503_8_gram1151_right.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a095a893a850a8a94384a140a1a381a081)) = box17503_8_gram1153_run0 := by decide +kernel

private def box17503_8_gram1153_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1153_run0.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a0))).map Grid.toRows)
private def box17503_8_gram1153_run8 : Option (Grid 11) := box17503_8_gram1153_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1153_run8_eq : (box17503_8_gram1153_run0.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a0)) = box17503_8_gram1153_run8 := by decide +kernel

private def box17503_8_gram1153_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1153_run8.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a08490))).map Grid.toRows)
private def box17503_8_gram1153_run16 : Option (Grid 11) := box17503_8_gram1153_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1153_run16_eq : (box17503_8_gram1153_run8.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a08490)) = box17503_8_gram1153_run16 := by decide +kernel

private def box17503_8_gram1153_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1153_run16.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295))).map Grid.toRows)
private def box17503_8_gram1153_run24 : Option (Grid 11) := box17503_8_gram1153_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1153_run24_eq : (box17503_8_gram1153_run16.bind (run row17503Orientation.signs 8 0xa921a980a280218082404230213082a932a993a8a298429840988295)) = box17503_8_gram1153_run24 := by decide +kernel

private def box17503_8_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1153_run24.bind (run row17503Orientation.signs 6 0xa921a980a280218082404230))).map Grid.toRows)
private def box17503_8_gram1153_run32 : Option (Grid 11) := box17503_8_gram1153_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1153_run32_eq : (box17503_8_gram1153_run24.bind (run row17503Orientation.signs 6 0xa921a980a280218082404230)) = box17503_8_gram1153_run32 := by decide +kernel

private theorem box17503_8_gram1153_run : box17503_8_gram1151_right.bind (run row17503Orientation.signs 38 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a095a893a850a8a94384a140a1a381a081) = box17503_8_gram1153_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a095a893a850a8a94384a140a1a381a081 box17503_8_gram1153_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a0 box17503_8_gram1153_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a08490 box17503_8_gram1153_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa921a980a280218082404230213082a932a993a8a298429840988295 box17503_8_gram1153_run24_eq (box17503_8_gram1153_run32_eq))))

def box17503_8_gram1153 : Tree 11 := .close 38 0xa921a980a280218082404230213082a932a993a8a298429840988295a28592859184a9439052438182a0849095a8a2859285a94390524381425182a095a893a850a8a94384a140a1a381a081
private theorem box17503_8_gram1153_checked : box17503_8_gram1153.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1151_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1153_run (by decide +kernel)

def box17503_8_gram1151 : Tree 11 := .split 23 0x905295a89285a94395a893a8a94382a093a8a943954354a14381a25193a853a851a850a884a150a1a381a0818031 1 10 (141283702193771) box17503_8_gram1152 box17503_8_gram1153
private theorem box17503_8_gram1151_checked : box17503_8_gram1151.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1150_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1151_run box17503_8_gram1151_left_eq box17503_8_gram1151_right_eq box17503_8_gram1152_checked box17503_8_gram1153_checked

private def box17503_8_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1150_right.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a14381503193a853a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_8_gram1154_run0 : Option (Grid 11) := box17503_8_gram1154_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1154_run0_eq : (box17503_8_gram1150_right.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a14381503193a853a851a884a1a381a08184318031)) = box17503_8_gram1154_run0 := by decide +kernel

private def box17503_8_gram1154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1154_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a143815031))).map Grid.toRows)
private def box17503_8_gram1154_run8 : Option (Grid 11) := box17503_8_gram1154_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1154_run8_eq : (box17503_8_gram1154_run0.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a143815031)) = box17503_8_gram1154_run8 := by decide +kernel

private def box17503_8_gram1154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1154_run8.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a943a251))).map Grid.toRows)
private def box17503_8_gram1154_run16 : Option (Grid 11) := box17503_8_gram1154_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1154_run16_eq : (box17503_8_gram1154_run8.bind (run row17503Orientation.signs 8 0xa2858295928595a893a882a5a943a251)) = box17503_8_gram1154_run16 := by decide +kernel

private theorem box17503_8_gram1154_run : box17503_8_gram1150_right.bind (run row17503Orientation.signs 24 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a14381503193a853a851a884a1a381a08184318031) = box17503_8_gram1154_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a14381503193a853a851a884a1a381a08184318031 box17503_8_gram1154_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a143815031 box17503_8_gram1154_run8_eq (box17503_8_gram1154_run16_eq))

private def box17503_8_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1154_run16 0 0 1 10 (141283702193771) false).map Grid.toRows)
private def box17503_8_gram1154_left : Option (Grid 11) := box17503_8_gram1154_leftRows.map Grid.ofRows
private theorem box17503_8_gram1154_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1154_run16 0 0 1 10 (141283702193771) false = box17503_8_gram1154_left := by decide +kernel

private def box17503_8_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1154_run16 0 0 1 10 (141283702193771) true).map Grid.toRows)
private def box17503_8_gram1154_right : Option (Grid 11) := box17503_8_gram1154_rightRows.map Grid.ofRows
private theorem box17503_8_gram1154_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1154_run16 0 0 1 10 (141283702193771) true = box17503_8_gram1154_right := by decide +kernel

private def box17503_8_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1154_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a851a8a943905284a140a1a381a081a251))).map Grid.toRows)
private def box17503_8_gram1155_run0 : Option (Grid 11) := box17503_8_gram1155_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run0_eq : (box17503_8_gram1154_left.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a851a8a943905284a140a1a381a081a251)) = box17503_8_gram1155_run0 := by decide +kernel

private def box17503_8_gram1155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1155_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a8))).map Grid.toRows)
private def box17503_8_gram1155_run8 : Option (Grid 11) := box17503_8_gram1155_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run8_eq : (box17503_8_gram1155_run0.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a8)) = box17503_8_gram1155_run8 := by decide +kernel

private def box17503_8_gram1155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1155_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a0))).map Grid.toRows)
private def box17503_8_gram1155_run16 : Option (Grid 11) := box17503_8_gram1155_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run16_eq : (box17503_8_gram1155_run8.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a0)) = box17503_8_gram1155_run16 := by decide +kernel

private def box17503_8_gram1155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1155_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a8))).map Grid.toRows)
private def box17503_8_gram1155_run24 : Option (Grid 11) := box17503_8_gram1155_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run24_eq : (box17503_8_gram1155_run16.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a8)) = box17503_8_gram1155_run24 := by decide +kernel

private def box17503_8_gram1155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1155_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a285))).map Grid.toRows)
private def box17503_8_gram1155_run32 : Option (Grid 11) := box17503_8_gram1155_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run32_eq : (box17503_8_gram1155_run24.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a285)) = box17503_8_gram1155_run32 := by decide +kernel

private def box17503_8_gram1155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1155_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502184909180))).map Grid.toRows)
private def box17503_8_gram1155_run40 : Option (Grid 11) := box17503_8_gram1155_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run40_eq : (box17503_8_gram1155_run32.bind (run row17503Orientation.signs 8 0x80944093905292a14381a251a941502184909180)) = box17503_8_gram1155_run40 := by decide +kernel

private def box17503_8_gram1155_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1155_run40.bind (run row17503Orientation.signs 2 0x80944093))).map Grid.toRows)
private def box17503_8_gram1155_run48 : Option (Grid 11) := box17503_8_gram1155_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1155_run48_eq : (box17503_8_gram1155_run40.bind (run row17503Orientation.signs 2 0x80944093)) = box17503_8_gram1155_run48 := by decide +kernel

private theorem box17503_8_gram1155_run : box17503_8_gram1154_left.bind (run row17503Orientation.signs 50 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a851a8a943905284a140a1a381a081a251) = box17503_8_gram1155_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a851a8a943905284a140a1a381a081a251 box17503_8_gram1155_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a8 box17503_8_gram1155_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a0 box17503_8_gram1155_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a8 box17503_8_gram1155_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a285 box17503_8_gram1155_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x80944093905292a14381a251a941502184909180 box17503_8_gram1155_run40_eq (box17503_8_gram1155_run48_eq))))))

def box17503_8_gram1155 : Tree 11 := .close 50 0x80944093905292a14381a251a94150218490918091302130321032a8509882a58295a2859043905292a1a25150212130321095a832a8509882a582959285a943a25121a095a893a8a94390434381a25121a093a851a8a943905284a140a1a381a081a251
private theorem box17503_8_gram1155_checked : box17503_8_gram1155.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1154_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1155_run (by decide +kernel)

private def box17503_8_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1154_right.bind (run row17503Orientation.signs 8 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a251215095a851a850a851a4a94384a1a381a081))).map Grid.toRows)
private def box17503_8_gram1156_run0 : Option (Grid 11) := box17503_8_gram1156_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1156_run0_eq : (box17503_8_gram1154_right.bind (run row17503Orientation.signs 8 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a251215095a851a850a851a4a94384a1a381a081)) = box17503_8_gram1156_run0 := by decide +kernel

private def box17503_8_gram1156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1156_run0.bind (run row17503Orientation.signs 8 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a2512150))).map Grid.toRows)
private def box17503_8_gram1156_run8 : Option (Grid 11) := box17503_8_gram1156_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1156_run8_eq : (box17503_8_gram1156_run0.bind (run row17503Orientation.signs 8 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a2512150)) = box17503_8_gram1156_run8 := by decide +kernel

private def box17503_8_gram1156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1156_run8.bind (run row17503Orientation.signs 8 0x312021a9a28591a43294a94392a1a25142512130321093a832a8))).map Grid.toRows)
private def box17503_8_gram1156_run16 : Option (Grid 11) := box17503_8_gram1156_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1156_run16_eq : (box17503_8_gram1156_run8.bind (run row17503Orientation.signs 8 0x312021a9a28591a43294a94392a1a25142512130321093a832a8)) = box17503_8_gram1156_run16 := by decide +kernel

private def box17503_8_gram1156_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1156_run16.bind (run row17503Orientation.signs 5 0x312021a9a28591a43294))).map Grid.toRows)
private def box17503_8_gram1156_run24 : Option (Grid 11) := box17503_8_gram1156_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1156_run24_eq : (box17503_8_gram1156_run16.bind (run row17503Orientation.signs 5 0x312021a9a28591a43294)) = box17503_8_gram1156_run24 := by decide +kernel

private theorem box17503_8_gram1156_run : box17503_8_gram1154_right.bind (run row17503Orientation.signs 29 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a251215095a851a850a851a4a94384a1a381a081) = box17503_8_gram1156_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a251215095a851a850a851a4a94384a1a381a081 box17503_8_gram1156_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a2512150 box17503_8_gram1156_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a9a28591a43294a94392a1a25142512130321093a832a8 box17503_8_gram1156_run16_eq (box17503_8_gram1156_run24_eq)))

def box17503_8_gram1156 : Tree 11 := .close 29 0x312021a9a28591a43294a94392a1a25142512130321093a832a882a58295a94354a192a14381a251215095a851a850a851a4a94384a1a381a081
private theorem box17503_8_gram1156_checked : box17503_8_gram1156.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1154_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1156_run (by decide +kernel)

def box17503_8_gram1154 : Tree 11 := .split 24 0xa2858295928595a893a882a5a943a251215093a850a8a943954354a14381503193a853a851a884a1a381a08184318031 1 10 (141283702193771) box17503_8_gram1155 box17503_8_gram1156
private theorem box17503_8_gram1154_checked : box17503_8_gram1154.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1150_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1154_run box17503_8_gram1154_left_eq box17503_8_gram1154_right_eq box17503_8_gram1155_checked box17503_8_gram1156_checked

def box17503_8_gram1150 : Tree 11 := .split 2 0xa9419031 1 8 (185849149819938) box17503_8_gram1151 box17503_8_gram1154
private theorem box17503_8_gram1150_checked : box17503_8_gram1150.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1144_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1150_run box17503_8_gram1150_left_eq box17503_8_gram1150_right_eq box17503_8_gram1151_checked box17503_8_gram1154_checked

def box17503_8_gram1144 : Tree 11 := .split 5 0x938191a891a451a4a371 8 10 (-59235188271883) box17503_8_gram1145 box17503_8_gram1150
theorem box17503_8_gram1144_checked : box17503_8_gram1144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1126_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1144_run box17503_8_gram1144_left_eq box17503_8_gram1144_right_eq box17503_8_gram1145_checked box17503_8_gram1150_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
