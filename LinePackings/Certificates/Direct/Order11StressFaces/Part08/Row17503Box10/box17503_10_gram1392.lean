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
private def box17503_10_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1368_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371))).map Grid.toRows)
private def box17503_10_gram1392_run0 : Option (Grid 11) := box17503_10_gram1392_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1392_run0_eq : (box17503_10_gram1368_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371)) = box17503_10_gram1392_run0 := by decide +kernel

private theorem box17503_10_gram1392_run : box17503_10_gram1368_right.bind (run row17503Orientation.signs 5 0x938191a891a451a4a371) = box17503_10_gram1392_run0 :=
  box17503_10_gram1392_run0_eq

private def box17503_10_gram1392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1392_run0 0 0 8 10 (-61167687849078) false).map Grid.toRows)
private def box17503_10_gram1392_left : Option (Grid 11) := box17503_10_gram1392_leftRows.map Grid.ofRows
private theorem box17503_10_gram1392_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1392_run0 0 0 8 10 (-61167687849078) false = box17503_10_gram1392_left := by decide +kernel

private def box17503_10_gram1392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1392_run0 0 0 8 10 (-61167687849078) true).map Grid.toRows)
private def box17503_10_gram1392_right : Option (Grid 11) := box17503_10_gram1392_rightRows.map Grid.ofRows
private theorem box17503_10_gram1392_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1392_run0 0 0 8 10 (-61167687849078) true = box17503_10_gram1392_right := by decide +kernel

private def box17503_10_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1392_left.bind (run row17503Orientation.signs 8 0x9031954354a193814381a94153a891a851a884a1))).map Grid.toRows)
private def box17503_10_gram1393_run0 : Option (Grid 11) := box17503_10_gram1393_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1393_run0_eq : (box17503_10_gram1392_left.bind (run row17503Orientation.signs 8 0x9031954354a193814381a94153a891a851a884a1)) = box17503_10_gram1393_run0 := by decide +kernel

private def box17503_10_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1393_run0.bind (run row17503Orientation.signs 2 0x90319543))).map Grid.toRows)
private def box17503_10_gram1393_run8 : Option (Grid 11) := box17503_10_gram1393_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1393_run8_eq : (box17503_10_gram1393_run0.bind (run row17503Orientation.signs 2 0x90319543)) = box17503_10_gram1393_run8 := by decide +kernel

private theorem box17503_10_gram1393_run : box17503_10_gram1392_left.bind (run row17503Orientation.signs 10 0x9031954354a193814381a94153a891a851a884a1) = box17503_10_gram1393_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9031954354a193814381a94153a891a851a884a1 box17503_10_gram1393_run0_eq (box17503_10_gram1393_run8_eq)

private def box17503_10_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1393_run8 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1393_left : Option (Grid 11) := box17503_10_gram1393_leftRows.map Grid.ofRows
private theorem box17503_10_gram1393_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1393_run8 0 0 1 8 (186794272551659) false = box17503_10_gram1393_left := by decide +kernel

private def box17503_10_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1393_run8 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1393_right : Option (Grid 11) := box17503_10_gram1393_rightRows.map Grid.ofRows
private theorem box17503_10_gram1393_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1393_run8 0 0 1 8 (186794272551659) true = box17503_10_gram1393_right := by decide +kernel

private def box17503_10_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1393_left.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a884a1a3818031))).map Grid.toRows)
private def box17503_10_gram1394_run0 : Option (Grid 11) := box17503_10_gram1394_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1394_run0_eq : (box17503_10_gram1393_left.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a884a1a3818031)) = box17503_10_gram1394_run0 := by decide +kernel

private theorem box17503_10_gram1394_run : box17503_10_gram1393_left.bind (run row17503Orientation.signs 8 0x93a8a9434381503193a884a1a3818031) = box17503_10_gram1394_run0 :=
  box17503_10_gram1394_run0_eq

private def box17503_10_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1394_run0 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1394_left : Option (Grid 11) := box17503_10_gram1394_leftRows.map Grid.ofRows
private theorem box17503_10_gram1394_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1394_run0 0 0 1 10 (142582292553344) false = box17503_10_gram1394_left := by decide +kernel

private def box17503_10_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1394_run0 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1394_right : Option (Grid 11) := box17503_10_gram1394_rightRows.map Grid.ofRows
private theorem box17503_10_gram1394_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1394_run0 0 0 1 10 (142582292553344) true = box17503_10_gram1394_right := by decide +kernel

private def box17503_10_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1394_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a893a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1395_run0 : Option (Grid 11) := box17503_10_gram1395_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run0_eq : (box17503_10_gram1394_left.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a893a851a850a8a94384a140a1a381a081)) = box17503_10_gram1395_run0 := by decide +kernel

private def box17503_10_gram1395_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a8))).map Grid.toRows)
private def box17503_10_gram1395_run8 : Option (Grid 11) := box17503_10_gram1395_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run8_eq : (box17503_10_gram1395_run0.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a8)) = box17503_10_gram1395_run8 := by decide +kernel

private def box17503_10_gram1395_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a8))).map Grid.toRows)
private def box17503_10_gram1395_run16 : Option (Grid 11) := box17503_10_gram1395_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run16_eq : (box17503_10_gram1395_run8.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a8)) = box17503_10_gram1395_run16 := by decide +kernel

private def box17503_10_gram1395_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295))).map Grid.toRows)
private def box17503_10_gram1395_run24 : Option (Grid 11) := box17503_10_gram1395_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run24_eq : (box17503_10_gram1395_run16.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295)) = box17503_10_gram1395_run24 := by decide +kernel

private def box17503_10_gram1395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a0))).map Grid.toRows)
private def box17503_10_gram1395_run32 : Option (Grid 11) := box17503_10_gram1395_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run32_eq : (box17503_10_gram1395_run24.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a0)) = box17503_10_gram1395_run32 := by decide +kernel

private def box17503_10_gram1395_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1))).map Grid.toRows)
private def box17503_10_gram1395_run40 : Option (Grid 11) := box17503_10_gram1395_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run40_eq : (box17503_10_gram1395_run32.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1)) = box17503_10_gram1395_run40 := by decide +kernel

private def box17503_10_gram1395_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a25121303210))).map Grid.toRows)
private def box17503_10_gram1395_run48 : Option (Grid 11) := box17503_10_gram1395_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run48_eq : (box17503_10_gram1395_run40.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a25121303210)) = box17503_10_gram1395_run48 := by decide +kernel

private def box17503_10_gram1395_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run48.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a251425184909180913021303210))).map Grid.toRows)
private def box17503_10_gram1395_run56 : Option (Grid 11) := box17503_10_gram1395_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run56_eq : (box17503_10_gram1395_run48.bind (run row17503Orientation.signs 8 0x321021a43294429392a142a14381a251425184909180913021303210)) = box17503_10_gram1395_run56 := by decide +kernel

private def box17503_10_gram1395_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1395_run56.bind (run row17503Orientation.signs 6 0x321021a43294429392a142a1))).map Grid.toRows)
private def box17503_10_gram1395_run64 : Option (Grid 11) := box17503_10_gram1395_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1395_run64_eq : (box17503_10_gram1395_run56.bind (run row17503Orientation.signs 6 0x321021a43294429392a142a1)) = box17503_10_gram1395_run64 := by decide +kernel

private theorem box17503_10_gram1395_run : box17503_10_gram1394_left.bind (run row17503Orientation.signs 70 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a893a851a850a8a94384a140a1a381a081) = box17503_10_gram1395_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a893a851a850a8a94384a140a1a381a081 box17503_10_gram1395_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a8 box17503_10_gram1395_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a8 box17503_10_gram1395_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295 box17503_10_gram1395_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a0 box17503_10_gram1395_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1 box17503_10_gram1395_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a25121303210 box17503_10_gram1395_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a43294429392a142a14381a251425184909180913021303210 box17503_10_gram1395_run56_eq (box17503_10_gram1395_run64_eq))))))))

def box17503_10_gram1395 : Tree 11 := .close 70 0x321021a43294429392a142a14381a25142518490918091302130321032a8429682a5905292a1a2512130321064a932a8a2512130321032a8829592a1a25182a021a095a8a285a943a25121a08295a285a25121a095a893a892a88295a285a943904392a1a25121a095a893a882a58295a94392a14381a251215095a893a851a850a8a94384a140a1a381a081
private theorem box17503_10_gram1395_checked : box17503_10_gram1395.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1394_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1395_run (by decide +kernel)

private def box17503_10_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1394_right.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a850a891a451a4a94384a1a381a081a031))).map Grid.toRows)
private def box17503_10_gram1396_run0 : Option (Grid 11) := box17503_10_gram1396_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1396_run0_eq : (box17503_10_gram1394_right.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a850a891a451a4a94384a1a381a081a031)) = box17503_10_gram1396_run0 := by decide +kernel

private def box17503_10_gram1396_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1396_run0.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a8))).map Grid.toRows)
private def box17503_10_gram1396_run8 : Option (Grid 11) := box17503_10_gram1396_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1396_run8_eq : (box17503_10_gram1396_run0.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a8)) = box17503_10_gram1396_run8 := by decide +kernel

private def box17503_10_gram1396_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1396_run8.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295))).map Grid.toRows)
private def box17503_10_gram1396_run16 : Option (Grid 11) := box17503_10_gram1396_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1396_run16_eq : (box17503_10_gram1396_run8.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295)) = box17503_10_gram1396_run16 := by decide +kernel

private def box17503_10_gram1396_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1396_run16.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a8))).map Grid.toRows)
private def box17503_10_gram1396_run24 : Option (Grid 11) := box17503_10_gram1396_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1396_run24_eq : (box17503_10_gram1396_run16.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a8)) = box17503_10_gram1396_run24 := by decide +kernel

private def box17503_10_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1396_run24.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285))).map Grid.toRows)
private def box17503_10_gram1396_run32 : Option (Grid 11) := box17503_10_gram1396_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1396_run32_eq : (box17503_10_gram1396_run24.bind (run row17503Orientation.signs 8 0xa291a251a94191802130321032a882a58295a285)) = box17503_10_gram1396_run32 := by decide +kernel

private def box17503_10_gram1396_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1396_run32.bind (run row17503Orientation.signs 2 0xa291a251))).map Grid.toRows)
private def box17503_10_gram1396_run40 : Option (Grid 11) := box17503_10_gram1396_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1396_run40_eq : (box17503_10_gram1396_run32.bind (run row17503Orientation.signs 2 0xa291a251)) = box17503_10_gram1396_run40 := by decide +kernel

private theorem box17503_10_gram1396_run : box17503_10_gram1394_right.bind (run row17503Orientation.signs 42 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a850a891a451a4a94384a1a381a081a031) = box17503_10_gram1396_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a850a891a451a4a94384a1a381a081a031 box17503_10_gram1396_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a8 box17503_10_gram1396_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295 box17503_10_gram1396_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a8 box17503_10_gram1396_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a251a94191802130321032a882a58295a285 box17503_10_gram1396_run32_eq (box17503_10_gram1396_run40_eq)))))

def box17503_10_gram1396 : Tree 11 := .close 42 0xa291a251a94191802130321032a882a58295a285905292a19081a2512130321095a832a88295a2859285a94395a893a882a58295a94392a14381a251215095a893a851a850a891a451a4a94384a1a381a081a031
private theorem box17503_10_gram1396_checked : box17503_10_gram1396.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1394_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1396_run (by decide +kernel)

def box17503_10_gram1394 : Tree 11 := .split 8 0x93a8a9434381503193a884a1a3818031 1 10 (142582292553344) box17503_10_gram1395 box17503_10_gram1396
private theorem box17503_10_gram1394_checked : box17503_10_gram1394.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1393_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1394_run box17503_10_gram1394_left_eq box17503_10_gram1394_right_eq box17503_10_gram1395_checked box17503_10_gram1396_checked

private def box17503_10_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1393_right.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a941215053a891a851a850a8a381a08150818031))).map Grid.toRows)
private def box17503_10_gram1397_run0 : Option (Grid 11) := box17503_10_gram1397_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1397_run0_eq : (box17503_10_gram1393_right.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a941215053a891a851a850a8a381a08150818031)) = box17503_10_gram1397_run0 := by decide +kernel

private def box17503_10_gram1397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1397_run0.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a9412150))).map Grid.toRows)
private def box17503_10_gram1397_run8 : Option (Grid 11) := box17503_10_gram1397_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1397_run8_eq : (box17503_10_gram1397_run0.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a9412150)) = box17503_10_gram1397_run8 := by decide +kernel

private def box17503_10_gram1397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1397_run8.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a8a251213032a8429682959285))).map Grid.toRows)
private def box17503_10_gram1397_run16 : Option (Grid 11) := box17503_10_gram1397_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1397_run16_eq : (box17503_10_gram1397_run8.bind (run row17503Orientation.signs 8 0x321021a4429392a1a2512130321032a8a251213032a8429682959285)) = box17503_10_gram1397_run16 := by decide +kernel

private def box17503_10_gram1397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1397_run16.bind (run row17503Orientation.signs 6 0x321021a4429392a1a2512130))).map Grid.toRows)
private def box17503_10_gram1397_run24 : Option (Grid 11) := box17503_10_gram1397_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1397_run24_eq : (box17503_10_gram1397_run16.bind (run row17503Orientation.signs 6 0x321021a4429392a1a2512130)) = box17503_10_gram1397_run24 := by decide +kernel

private theorem box17503_10_gram1397_run : box17503_10_gram1393_right.bind (run row17503Orientation.signs 30 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a941215053a891a851a850a8a381a08150818031) = box17503_10_gram1397_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a941215053a891a851a850a8a381a08150818031 box17503_10_gram1397_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a9412150 box17503_10_gram1397_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a4429392a1a2512130321032a8a251213032a8429682959285 box17503_10_gram1397_run16_eq (box17503_10_gram1397_run24_eq)))

def box17503_10_gram1397 : Tree 11 := .close 30 0x321021a4429392a1a2512130321032a8a251213032a842968295928564a995a893a882a54351a251a941215053a891a851a850a8a381a08150818031
private theorem box17503_10_gram1397_checked : box17503_10_gram1397.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1393_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1397_run (by decide +kernel)

def box17503_10_gram1393 : Tree 11 := .split 10 0x9031954354a193814381a94153a891a851a884a1 1 8 (186794272551659) box17503_10_gram1394 box17503_10_gram1397
private theorem box17503_10_gram1393_checked : box17503_10_gram1393.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1392_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1393_run box17503_10_gram1393_left_eq box17503_10_gram1393_right_eq box17503_10_gram1394_checked box17503_10_gram1397_checked

private def box17503_10_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1392_right.bind (run row17503Orientation.signs 6 0x93a854a1a941903153a851a8))).map Grid.toRows)
private def box17503_10_gram1398_run0 : Option (Grid 11) := box17503_10_gram1398_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1398_run0_eq : (box17503_10_gram1392_right.bind (run row17503Orientation.signs 6 0x93a854a1a941903153a851a8)) = box17503_10_gram1398_run0 := by decide +kernel

private theorem box17503_10_gram1398_run : box17503_10_gram1392_right.bind (run row17503Orientation.signs 6 0x93a854a1a941903153a851a8) = box17503_10_gram1398_run0 :=
  box17503_10_gram1398_run0_eq

private def box17503_10_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1398_run0 0 0 1 8 (186794272551659) false).map Grid.toRows)
private def box17503_10_gram1398_left : Option (Grid 11) := box17503_10_gram1398_leftRows.map Grid.ofRows
private theorem box17503_10_gram1398_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1398_run0 0 0 1 8 (186794272551659) false = box17503_10_gram1398_left := by decide +kernel

private def box17503_10_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1398_run0 0 0 1 8 (186794272551659) true).map Grid.toRows)
private def box17503_10_gram1398_right : Option (Grid 11) := box17503_10_gram1398_rightRows.map Grid.ofRows
private theorem box17503_10_gram1398_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1398_run0 0 0 1 8 (186794272551659) true = box17503_10_gram1398_right := by decide +kernel

private def box17503_10_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1398_left.bind (run row17503Orientation.signs 8 0x93a8a94395434381a25184a150a1a381a0818031))).map Grid.toRows)
private def box17503_10_gram1399_run0 : Option (Grid 11) := box17503_10_gram1399_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1399_run0_eq : (box17503_10_gram1398_left.bind (run row17503Orientation.signs 8 0x93a8a94395434381a25184a150a1a381a0818031)) = box17503_10_gram1399_run0 := by decide +kernel

private def box17503_10_gram1399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1399_run0.bind (run row17503Orientation.signs 2 0x93a8a943))).map Grid.toRows)
private def box17503_10_gram1399_run8 : Option (Grid 11) := box17503_10_gram1399_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1399_run8_eq : (box17503_10_gram1399_run0.bind (run row17503Orientation.signs 2 0x93a8a943)) = box17503_10_gram1399_run8 := by decide +kernel

private theorem box17503_10_gram1399_run : box17503_10_gram1398_left.bind (run row17503Orientation.signs 10 0x93a8a94395434381a25184a150a1a381a0818031) = box17503_10_gram1399_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x93a8a94395434381a25184a150a1a381a0818031 box17503_10_gram1399_run0_eq (box17503_10_gram1399_run8_eq)

private def box17503_10_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1399_run8 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1399_left : Option (Grid 11) := box17503_10_gram1399_leftRows.map Grid.ofRows
private theorem box17503_10_gram1399_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1399_run8 0 0 1 10 (142582292553344) false = box17503_10_gram1399_left := by decide +kernel

private def box17503_10_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1399_run8 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1399_right : Option (Grid 11) := box17503_10_gram1399_rightRows.map Grid.ofRows
private theorem box17503_10_gram1399_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1399_run8 0 0 1 10 (142582292553344) true = box17503_10_gram1399_right := by decide +kernel

private def box17503_10_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1399_left.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_10_gram1400_run0 : Option (Grid 11) := box17503_10_gram1400_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run0_eq : (box17503_10_gram1399_left.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251)) = box17503_10_gram1400_run0 := by decide +kernel

private def box17503_10_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1400_run0.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a8))).map Grid.toRows)
private def box17503_10_gram1400_run8 : Option (Grid 11) := box17503_10_gram1400_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run8_eq : (box17503_10_gram1400_run0.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a8)) = box17503_10_gram1400_run8 := by decide +kernel

private def box17503_10_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1400_run8.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a9435043))).map Grid.toRows)
private def box17503_10_gram1400_run16 : Option (Grid 11) := box17503_10_gram1400_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run16_eq : (box17503_10_gram1400_run8.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a9435043)) = box17503_10_gram1400_run16 := by decide +kernel

private def box17503_10_gram1400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1400_run16.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043))).map Grid.toRows)
private def box17503_10_gram1400_run24 : Option (Grid 11) := box17503_10_gram1400_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run24_eq : (box17503_10_gram1400_run16.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043)) = box17503_10_gram1400_run24 := by decide +kernel

private def box17503_10_gram1400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1400_run24.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052))).map Grid.toRows)
private def box17503_10_gram1400_run32 : Option (Grid 11) := box17503_10_gram1400_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run32_eq : (box17503_10_gram1400_run24.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052)) = box17503_10_gram1400_run32 := by decide +kernel

private def box17503_10_gram1400_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1400_run32.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a041))).map Grid.toRows)
private def box17503_10_gram1400_run40 : Option (Grid 11) := box17503_10_gram1400_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run40_eq : (box17503_10_gram1400_run32.bind (run row17503Orientation.signs 8 0x2054429350929052504292a150a1a2514251a941a041)) = box17503_10_gram1400_run40 := by decide +kernel

private def box17503_10_gram1400_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1400_run40.bind (run row17503Orientation.signs 3 0x205442935092))).map Grid.toRows)
private def box17503_10_gram1400_run48 : Option (Grid 11) := box17503_10_gram1400_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1400_run48_eq : (box17503_10_gram1400_run40.bind (run row17503Orientation.signs 3 0x205442935092)) = box17503_10_gram1400_run48 := by decide +kernel

private theorem box17503_10_gram1400_run : box17503_10_gram1399_left.bind (run row17503Orientation.signs 51 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251) = box17503_10_gram1400_run48 :=
  run_from_eq row17503Orientation.signs 8 43 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251 box17503_10_gram1400_run0_eq (run_from_eq row17503Orientation.signs 8 35 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a8 box17503_10_gram1400_run8_eq (run_from_eq row17503Orientation.signs 8 27 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a9435043 box17503_10_gram1400_run16_eq (run_from_eq row17503Orientation.signs 8 19 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043 box17503_10_gram1400_run24_eq (run_from_eq row17503Orientation.signs 8 11 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052 box17503_10_gram1400_run32_eq (run_from_eq row17503Orientation.signs 8 3 0x2054429350929052504292a150a1a2514251a941a041 box17503_10_gram1400_run40_eq (box17503_10_gram1400_run48_eq))))))

def box17503_10_gram1400 : Tree 11 := .close 51 0x2054429350929052504292a150a1a2514251a941a04121a091803240913042984098a2859052a04182a0849040988295a28592859043905282a095a893a882959285a943504354a14381a25182a0215095a893a853a851a850a8a94384a140a1a381a081a251
private theorem box17503_10_gram1400_checked : box17503_10_gram1400.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1399_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1400_run (by decide +kernel)

private def box17503_10_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1399_right.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a850a851a4a94384a154a140a1a381a081))).map Grid.toRows)
private def box17503_10_gram1401_run0 : Option (Grid 11) := box17503_10_gram1401_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run0_eq : (box17503_10_gram1399_right.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a850a851a4a94384a154a140a1a381a081)) = box17503_10_gram1401_run0 := by decide +kernel

private def box17503_10_gram1401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a8))).map Grid.toRows)
private def box17503_10_gram1401_run8 : Option (Grid 11) := box17503_10_gram1401_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run8_eq : (box17503_10_gram1401_run0.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a8)) = box17503_10_gram1401_run8 := by decide +kernel

private def box17503_10_gram1401_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a943))).map Grid.toRows)
private def box17503_10_gram1401_run16 : Option (Grid 11) := box17503_10_gram1401_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run16_eq : (box17503_10_gram1401_run8.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a943)) = box17503_10_gram1401_run16 := by decide +kernel

private def box17503_10_gram1401_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a0))).map Grid.toRows)
private def box17503_10_gram1401_run24 : Option (Grid 11) := box17503_10_gram1401_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run24_eq : (box17503_10_gram1401_run16.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a0)) = box17503_10_gram1401_run24 := by decide +kernel

private def box17503_10_gram1401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295))).map Grid.toRows)
private def box17503_10_gram1401_run32 : Option (Grid 11) := box17503_10_gram1401_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run32_eq : (box17503_10_gram1401_run24.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295)) = box17503_10_gram1401_run32 := by decide +kernel

private def box17503_10_gram1401_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a943))).map Grid.toRows)
private def box17503_10_gram1401_run40 : Option (Grid 11) := box17503_10_gram1401_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run40_eq : (box17503_10_gram1401_run32.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a943)) = box17503_10_gram1401_run40 := by decide +kernel

private def box17503_10_gram1401_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run40.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a8))).map Grid.toRows)
private def box17503_10_gram1401_run48 : Option (Grid 11) := box17503_10_gram1401_run48Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run48_eq : (box17503_10_gram1401_run40.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a8)) = box17503_10_gram1401_run48 := by decide +kernel

private def box17503_10_gram1401_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run48.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381))).map Grid.toRows)
private def box17503_10_gram1401_run56 : Option (Grid 11) := box17503_10_gram1401_run56Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run56_eq : (box17503_10_gram1401_run48.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381)) = box17503_10_gram1401_run56 := by decide +kernel

private def box17503_10_gram1401_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run56.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a8))).map Grid.toRows)
private def box17503_10_gram1401_run64 : Option (Grid 11) := box17503_10_gram1401_run64Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run64_eq : (box17503_10_gram1401_run56.bind (run row17503Orientation.signs 8 0xa932a9413290a28091803240a31082a993a8)) = box17503_10_gram1401_run64 := by decide +kernel

private def box17503_10_gram1401_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1401_run64.bind (run row17503Orientation.signs 1 0xa932))).map Grid.toRows)
private def box17503_10_gram1401_run72 : Option (Grid 11) := box17503_10_gram1401_run72Rows.map Grid.ofRows
private theorem box17503_10_gram1401_run72_eq : (box17503_10_gram1401_run64.bind (run row17503Orientation.signs 1 0xa932)) = box17503_10_gram1401_run72 := by decide +kernel

private theorem box17503_10_gram1401_run : box17503_10_gram1399_right.bind (run row17503Orientation.signs 73 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a850a851a4a94384a154a140a1a381a081) = box17503_10_gram1401_run72 :=
  run_from_eq row17503Orientation.signs 8 65 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a850a851a4a94384a154a140a1a381a081 box17503_10_gram1401_run0_eq (run_from_eq row17503Orientation.signs 8 57 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a8 box17503_10_gram1401_run8_eq (run_from_eq row17503Orientation.signs 8 49 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a943 box17503_10_gram1401_run16_eq (run_from_eq row17503Orientation.signs 8 41 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a0 box17503_10_gram1401_run24_eq (run_from_eq row17503Orientation.signs 8 33 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295 box17503_10_gram1401_run32_eq (run_from_eq row17503Orientation.signs 8 25 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a943 box17503_10_gram1401_run40_eq (run_from_eq row17503Orientation.signs 8 17 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a8 box17503_10_gram1401_run48_eq (run_from_eq row17503Orientation.signs 8 9 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381 box17503_10_gram1401_run56_eq (run_from_eq row17503Orientation.signs 8 1 0xa932a9413290a28091803240a31082a993a8 box17503_10_gram1401_run64_eq (box17503_10_gram1401_run72_eq)))))))))

def box17503_10_gram1401 : Tree 11 := .close 73 0xa932a9413290a28091803240a31082a993a832a84298a09882959285904390524381a251a94182a0849091802130321095a893a832a8a0988295a285928591a4a9439052438182a021a08490913095a88295a2859285a94390439052a25182a021a095a893a892a882a58295928551a4a94354a14381a25182a0215095a893a851a850a851a4a94384a154a140a1a381a081
private theorem box17503_10_gram1401_checked : box17503_10_gram1401.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1399_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1401_run (by decide +kernel)

def box17503_10_gram1399 : Tree 11 := .split 10 0x93a8a94395434381a25184a150a1a381a0818031 1 10 (142582292553344) box17503_10_gram1400 box17503_10_gram1401
private theorem box17503_10_gram1399_checked : box17503_10_gram1399.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1398_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1399_run box17503_10_gram1399_left_eq box17503_10_gram1399_right_eq box17503_10_gram1400_checked box17503_10_gram1401_checked

private def box17503_10_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1398_right.bind (run row17503Orientation.signs 6 0x91a895434381508184318031))).map Grid.toRows)
private def box17503_10_gram1402_run0 : Option (Grid 11) := box17503_10_gram1402_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1402_run0_eq : (box17503_10_gram1398_right.bind (run row17503Orientation.signs 6 0x91a895434381508184318031)) = box17503_10_gram1402_run0 := by decide +kernel

private theorem box17503_10_gram1402_run : box17503_10_gram1398_right.bind (run row17503Orientation.signs 6 0x91a895434381508184318031) = box17503_10_gram1402_run0 :=
  box17503_10_gram1402_run0_eq

private def box17503_10_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1402_run0 0 0 1 10 (142582292553344) false).map Grid.toRows)
private def box17503_10_gram1402_left : Option (Grid 11) := box17503_10_gram1402_leftRows.map Grid.ofRows
private theorem box17503_10_gram1402_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1402_run0 0 0 1 10 (142582292553344) false = box17503_10_gram1402_left := by decide +kernel

private def box17503_10_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1402_run0 0 0 1 10 (142582292553344) true).map Grid.toRows)
private def box17503_10_gram1402_right : Option (Grid 11) := box17503_10_gram1402_rightRows.map Grid.ofRows
private theorem box17503_10_gram1402_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1402_run0 0 0 1 10 (142582292553344) true = box17503_10_gram1402_right := by decide +kernel

private def box17503_10_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1402_left.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1438193a851a884a1a381a081a251a941))).map Grid.toRows)
private def box17503_10_gram1403_run0 : Option (Grid 11) := box17503_10_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1403_run0_eq : (box17503_10_gram1402_left.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1438193a851a884a1a381a081a251a941)) = box17503_10_gram1403_run0 := by decide +kernel

private def box17503_10_gram1403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1403_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1))).map Grid.toRows)
private def box17503_10_gram1403_run8 : Option (Grid 11) := box17503_10_gram1403_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1403_run8_eq : (box17503_10_gram1403_run0.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1)) = box17503_10_gram1403_run8 := by decide +kernel

private def box17503_10_gram1403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1403_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28595a8))).map Grid.toRows)
private def box17503_10_gram1403_run16 : Option (Grid 11) := box17503_10_gram1403_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1403_run16_eq : (box17503_10_gram1403_run8.bind (run row17503Orientation.signs 8 0xa25121a0a285a25121a08295a28595a8)) = box17503_10_gram1403_run16 := by decide +kernel

private theorem box17503_10_gram1403_run : box17503_10_gram1402_left.bind (run row17503Orientation.signs 24 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1438193a851a884a1a381a081a251a941) = box17503_10_gram1403_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1438193a851a884a1a381a081a251a941 box17503_10_gram1403_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1 box17503_10_gram1403_run8_eq (box17503_10_gram1403_run16_eq))

private def box17503_10_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1403_run16 0 0 8 10 (-54905025948750) false).map Grid.toRows)
private def box17503_10_gram1403_left : Option (Grid 11) := box17503_10_gram1403_leftRows.map Grid.ofRows
private theorem box17503_10_gram1403_left_eq : splitChild? row17503Orientation.signs box17503_10_gram1403_run16 0 0 8 10 (-54905025948750) false = box17503_10_gram1403_left := by decide +kernel

private def box17503_10_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_10_gram1403_run16 0 0 8 10 (-54905025948750) true).map Grid.toRows)
private def box17503_10_gram1403_right : Option (Grid 11) := box17503_10_gram1403_rightRows.map Grid.ofRows
private theorem box17503_10_gram1403_right_eq : splitChild? row17503Orientation.signs box17503_10_gram1403_run16 0 0 8 10 (-54905025948750) true = box17503_10_gram1403_right := by decide +kernel

private def box17503_10_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1403_left.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a851a850a882a5a943a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1404_run0 : Option (Grid 11) := box17503_10_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1404_run0_eq : (box17503_10_gram1403_left.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a851a850a882a5a943a381a081a25121a0)) = box17503_10_gram1404_run0 := by decide +kernel

private def box17503_10_gram1404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1404_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a8))).map Grid.toRows)
private def box17503_10_gram1404_run8 : Option (Grid 11) := box17503_10_gram1404_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1404_run8_eq : (box17503_10_gram1404_run0.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a8)) = box17503_10_gram1404_run8 := by decide +kernel

private def box17503_10_gram1404_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1404_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a2519031))).map Grid.toRows)
private def box17503_10_gram1404_run16 : Option (Grid 11) := box17503_10_gram1404_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1404_run16_eq : (box17503_10_gram1404_run8.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a2519031)) = box17503_10_gram1404_run16 := by decide +kernel

private def box17503_10_gram1404_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1404_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a098))).map Grid.toRows)
private def box17503_10_gram1404_run24 : Option (Grid 11) := box17503_10_gram1404_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1404_run24_eq : (box17503_10_gram1404_run16.bind (run row17503Orientation.signs 8 0xa291a251a921a28091802130a210321082a932a8a098)) = box17503_10_gram1404_run24 := by decide +kernel

private def box17503_10_gram1404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1404_run24.bind (run row17503Orientation.signs 3 0xa291a251a921))).map Grid.toRows)
private def box17503_10_gram1404_run32 : Option (Grid 11) := box17503_10_gram1404_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1404_run32_eq : (box17503_10_gram1404_run24.bind (run row17503Orientation.signs 3 0xa291a251a921)) = box17503_10_gram1404_run32 := by decide +kernel

private theorem box17503_10_gram1404_run : box17503_10_gram1403_left.bind (run row17503Orientation.signs 35 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a851a850a882a5a943a381a081a25121a0) = box17503_10_gram1404_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a851a850a882a5a943a381a081a25121a0 box17503_10_gram1404_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a8 box17503_10_gram1404_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a2519031 box17503_10_gram1404_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa291a251a921a28091802130a210321082a932a8a098 box17503_10_gram1404_run24_eq (box17503_10_gram1404_run32_eq))))

def box17503_10_gram1404 : Tree 11 := .close 35 0xa291a251a921a28091802130a210321082a932a8a09882a58295a943905292a14351a251903150212130321095a893a853a832a891a851a850a882a5a943a381a081a25121a0
private theorem box17503_10_gram1404_checked : box17503_10_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1403_left = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1404_run (by decide +kernel)

private def box17503_10_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1403_right.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_10_gram1405_run0 : Option (Grid 11) := box17503_10_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1405_run0_eq : (box17503_10_gram1403_right.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0)) = box17503_10_gram1405_run0 := by decide +kernel

private def box17503_10_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1405_run0.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8))).map Grid.toRows)
private def box17503_10_gram1405_run8 : Option (Grid 11) := box17503_10_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1405_run8_eq : (box17503_10_gram1405_run0.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8)) = box17503_10_gram1405_run8 := by decide +kernel

private def box17503_10_gram1405_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1405_run8.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381))).map Grid.toRows)
private def box17503_10_gram1405_run16 : Option (Grid 11) := box17503_10_gram1405_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1405_run16_eq : (box17503_10_gram1405_run8.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381)) = box17503_10_gram1405_run16 := by decide +kernel

private def box17503_10_gram1405_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1405_run16.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8))).map Grid.toRows)
private def box17503_10_gram1405_run24 : Option (Grid 11) := box17503_10_gram1405_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1405_run24_eq : (box17503_10_gram1405_run16.bind (run row17503Orientation.signs 8 0xa932a251a9413290918092302130a310321093a832a8)) = box17503_10_gram1405_run24 := by decide +kernel

private def box17503_10_gram1405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1405_run24.bind (run row17503Orientation.signs 3 0xa932a251a941))).map Grid.toRows)
private def box17503_10_gram1405_run32 : Option (Grid 11) := box17503_10_gram1405_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1405_run32_eq : (box17503_10_gram1405_run24.bind (run row17503Orientation.signs 3 0xa932a251a941)) = box17503_10_gram1405_run32 := by decide +kernel

private theorem box17503_10_gram1405_run : box17503_10_gram1403_right.bind (run row17503Orientation.signs 35 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0) = box17503_10_gram1405_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0 box17503_10_gram1405_run0_eq (run_from_eq row17503Orientation.signs 8 19 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8 box17503_10_gram1405_run8_eq (run_from_eq row17503Orientation.signs 8 11 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381 box17503_10_gram1405_run16_eq (run_from_eq row17503Orientation.signs 8 3 0xa932a251a9413290918092302130a310321093a832a8 box17503_10_gram1405_run24_eq (box17503_10_gram1405_run32_eq))))

def box17503_10_gram1405 : Tree 11 := .close 35 0xa932a251a9413290918092302130a310321093a832a8a09882a58295a9439043905292a14381a251503121a095a893a853a851a850a8a285a94384a140a1a381a081a25121a0
private theorem box17503_10_gram1405_checked : box17503_10_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1403_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1405_run (by decide +kernel)

def box17503_10_gram1403 : Tree 11 := .split 24 0xa25121a0a285a25121a08295a28595a882959285a94395a893a882a5a94354a1438193a851a884a1a381a081a251a941 8 10 (-54905025948750) box17503_10_gram1404 box17503_10_gram1405
private theorem box17503_10_gram1403_checked : box17503_10_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1402_left = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1403_run box17503_10_gram1403_left_eq box17503_10_gram1403_right_eq box17503_10_gram1404_checked box17503_10_gram1405_checked

private def box17503_10_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1402_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a850a891a451a454a1a381a081a941a031))).map Grid.toRows)
private def box17503_10_gram1406_run0 : Option (Grid 11) := box17503_10_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_10_gram1406_run0_eq : (box17503_10_gram1402_right.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a850a891a451a454a1a381a081a941a031)) = box17503_10_gram1406_run0 := by decide +kernel

private def box17503_10_gram1406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1406_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a8))).map Grid.toRows)
private def box17503_10_gram1406_run8 : Option (Grid 11) := box17503_10_gram1406_run8Rows.map Grid.ofRows
private theorem box17503_10_gram1406_run8_eq : (box17503_10_gram1406_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a8)) = box17503_10_gram1406_run8 := by decide +kernel

private def box17503_10_gram1406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1406_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a943))).map Grid.toRows)
private def box17503_10_gram1406_run16 : Option (Grid 11) := box17503_10_gram1406_run16Rows.map Grid.ofRows
private theorem box17503_10_gram1406_run16_eq : (box17503_10_gram1406_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a943)) = box17503_10_gram1406_run16 := by decide +kernel

private def box17503_10_gram1406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1406_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a2512150))).map Grid.toRows)
private def box17503_10_gram1406_run24 : Option (Grid 11) := box17503_10_gram1406_run24Rows.map Grid.ofRows
private theorem box17503_10_gram1406_run24_eq : (box17503_10_gram1406_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a2512150)) = box17503_10_gram1406_run24 := by decide +kernel

private def box17503_10_gram1406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1406_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25121303210))).map Grid.toRows)
private def box17503_10_gram1406_run32 : Option (Grid 11) := box17503_10_gram1406_run32Rows.map Grid.ofRows
private theorem box17503_10_gram1406_run32_eq : (box17503_10_gram1406_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a14351a25121303210)) = box17503_10_gram1406_run32 := by decide +kernel

private def box17503_10_gram1406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_10_gram1406_run32.bind (run row17503Orientation.signs 1 0x3210))).map Grid.toRows)
private def box17503_10_gram1406_run40 : Option (Grid 11) := box17503_10_gram1406_run40Rows.map Grid.ofRows
private theorem box17503_10_gram1406_run40_eq : (box17503_10_gram1406_run32.bind (run row17503Orientation.signs 1 0x3210)) = box17503_10_gram1406_run40 := by decide +kernel

private theorem box17503_10_gram1406_run : box17503_10_gram1402_right.bind (run row17503Orientation.signs 41 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a850a891a451a454a1a381a081a941a031) = box17503_10_gram1406_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a850a891a451a454a1a381a081a941a031 box17503_10_gram1406_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a8 box17503_10_gram1406_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a943 box17503_10_gram1406_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a2512150 box17503_10_gram1406_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x321032542154429392a14351a25121303210 box17503_10_gram1406_run32_eq (box17503_10_gram1406_run40_eq)))))

def box17503_10_gram1406 : Tree 11 := .close 41 0x321032542154429392a14351a2512130321032a8429682a58295a2859285a251215064a995a893a882a5829591a451a4a94354a192a14351a25195a893a853a851a850a891a451a454a1a381a081a941a031
private theorem box17503_10_gram1406_checked : box17503_10_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1402_right = true :=
  Tree.checkToFrom_close_eq box17503_10_gram1406_run (by decide +kernel)

def box17503_10_gram1402 : Tree 11 := .split 6 0x91a895434381508184318031 1 10 (142582292553344) box17503_10_gram1403 box17503_10_gram1406
private theorem box17503_10_gram1402_checked : box17503_10_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1398_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1402_run box17503_10_gram1402_left_eq box17503_10_gram1402_right_eq box17503_10_gram1403_checked box17503_10_gram1406_checked

def box17503_10_gram1398 : Tree 11 := .split 6 0x93a854a1a941903153a851a8 1 8 (186794272551659) box17503_10_gram1399 box17503_10_gram1402
private theorem box17503_10_gram1398_checked : box17503_10_gram1398.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1392_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1398_run box17503_10_gram1398_left_eq box17503_10_gram1398_right_eq box17503_10_gram1399_checked box17503_10_gram1402_checked

def box17503_10_gram1392 : Tree 11 := .split 5 0x938191a891a451a4a371 8 10 (-61167687849078) box17503_10_gram1393 box17503_10_gram1398
theorem box17503_10_gram1392_checked : box17503_10_gram1392.checkToFrom row17503Orientation.signs (fun _ => false) box17503_10_gram1368_right = true :=
  Tree.checkToFrom_split_eq box17503_10_gram1392_run box17503_10_gram1392_left_eq box17503_10_gram1392_right_eq box17503_10_gram1393_checked box17503_10_gram1398_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
