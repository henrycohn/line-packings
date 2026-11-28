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
private theorem box17503_9_gram1180_run : box17503_9_gram1179_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1179_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1179_left

private def box17503_9_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1179_left 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1180_left : Option (Grid 11) := box17503_9_gram1180_leftRows.map Grid.ofRows
private theorem box17503_9_gram1180_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1179_left 0 0 1 10 (135645544046627) false = box17503_9_gram1180_left := by decide +kernel

private def box17503_9_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1179_left 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1180_right : Option (Grid 11) := box17503_9_gram1180_rightRows.map Grid.ofRows
private theorem box17503_9_gram1180_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1179_left 0 0 1 10 (135645544046627) true = box17503_9_gram1180_right := by decide +kernel

private theorem box17503_9_gram1181_run : box17503_9_gram1180_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram1180_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram1180_left

private def box17503_9_gram1181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1180_left 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1181_left : Option (Grid 11) := box17503_9_gram1181_leftRows.map Grid.ofRows
private theorem box17503_9_gram1181_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1180_left 0 0 8 10 (-85348871611687) false = box17503_9_gram1181_left := by decide +kernel

private def box17503_9_gram1181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1180_left 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1181_right : Option (Grid 11) := box17503_9_gram1181_rightRows.map Grid.ofRows
private theorem box17503_9_gram1181_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1180_left 0 0 8 10 (-85348871611687) true = box17503_9_gram1181_right := by decide +kernel

private def box17503_9_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1181_left.bind (run row17503Orientation.signs 4 0xa251a94191a851a8))).map Grid.toRows)
private def box17503_9_gram1182_run0 : Option (Grid 11) := box17503_9_gram1182_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1182_run0_eq : (box17503_9_gram1181_left.bind (run row17503Orientation.signs 4 0xa251a94191a851a8)) = box17503_9_gram1182_run0 := by decide +kernel

private theorem box17503_9_gram1182_run : box17503_9_gram1181_left.bind (run row17503Orientation.signs 4 0xa251a94191a851a8) = box17503_9_gram1182_run0 :=
  box17503_9_gram1182_run0_eq

private def box17503_9_gram1182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1182_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1182_left : Option (Grid 11) := box17503_9_gram1182_leftRows.map Grid.ofRows
private theorem box17503_9_gram1182_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1182_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1182_left := by decide +kernel

private def box17503_9_gram1182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1182_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1182_right : Option (Grid 11) := box17503_9_gram1182_rightRows.map Grid.ofRows
private theorem box17503_9_gram1182_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1182_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1182_right := by decide +kernel

private def box17503_9_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1182_left.bind (run row17503Orientation.signs 8 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a14381408182a053a850a884a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1183_run0 : Option (Grid 11) := box17503_9_gram1183_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1183_run0_eq : (box17503_9_gram1182_left.bind (run row17503Orientation.signs 8 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a14381408182a053a850a884a1a3819381a0818031)) = box17503_9_gram1183_run0 := by decide +kernel

private def box17503_9_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1183_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a143814081))).map Grid.toRows)
private def box17503_9_gram1183_run8 : Option (Grid 11) := box17503_9_gram1183_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1183_run8_eq : (box17503_9_gram1183_run0.bind (run row17503Orientation.signs 8 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a143814081)) = box17503_9_gram1183_run8 := by decide +kernel

private def box17503_9_gram1183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1183_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a941409891a2905292a121a0))).map Grid.toRows)
private def box17503_9_gram1183_run16 : Option (Grid 11) := box17503_9_gram1183_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1183_run16_eq : (box17503_9_gram1183_run8.bind (run row17503Orientation.signs 8 0x809490a292a1a941409891a2905292a121a0)) = box17503_9_gram1183_run16 := by decide +kernel

private def box17503_9_gram1183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1183_run16.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_9_gram1183_run24 : Option (Grid 11) := box17503_9_gram1183_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1183_run24_eq : (box17503_9_gram1183_run16.bind (run row17503Orientation.signs 1 0x8094)) = box17503_9_gram1183_run24 := by decide +kernel

private theorem box17503_9_gram1183_run : box17503_9_gram1182_left.bind (run row17503Orientation.signs 25 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a14381408182a053a850a884a1a3819381a0818031) = box17503_9_gram1183_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a14381408182a053a850a884a1a3819381a0818031 box17503_9_gram1183_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a143814081 box17503_9_gram1183_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a292a1a941409891a2905292a121a0 box17503_9_gram1183_run16_eq (box17503_9_gram1183_run24_eq)))

def box17503_9_gram1183 : Tree 11 := .close 25 0x809490a292a1a941409891a2905292a121a0a28582a0a285a943954354a14381408182a053a850a884a1a3819381a0818031
private theorem box17503_9_gram1183_checked : box17503_9_gram1183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1182_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1183_run (by decide +kernel)

private def box17503_9_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1182_right.bind (run row17503Orientation.signs 8 0xa25121a07453954375a154a193814381a081a251a031903175a853a891a851a884a1a381938184318031))).map Grid.toRows)
private def box17503_9_gram1184_run0 : Option (Grid 11) := box17503_9_gram1184_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1184_run0_eq : (box17503_9_gram1182_right.bind (run row17503Orientation.signs 8 0xa25121a07453954375a154a193814381a081a251a031903175a853a891a851a884a1a381938184318031)) = box17503_9_gram1184_run0 := by decide +kernel

private def box17503_9_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1184_run0.bind (run row17503Orientation.signs 8 0xa25121a07453954375a154a193814381a081a251a031903175a8))).map Grid.toRows)
private def box17503_9_gram1184_run8 : Option (Grid 11) := box17503_9_gram1184_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1184_run8_eq : (box17503_9_gram1184_run0.bind (run row17503Orientation.signs 8 0xa25121a07453954375a154a193814381a081a251a031903175a8)) = box17503_9_gram1184_run8 := by decide +kernel

private def box17503_9_gram1184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1184_run8.bind (run row17503Orientation.signs 5 0xa25121a07453954375a1))).map Grid.toRows)
private def box17503_9_gram1184_run16 : Option (Grid 11) := box17503_9_gram1184_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1184_run16_eq : (box17503_9_gram1184_run8.bind (run row17503Orientation.signs 5 0xa25121a07453954375a1)) = box17503_9_gram1184_run16 := by decide +kernel

private theorem box17503_9_gram1184_run : box17503_9_gram1182_right.bind (run row17503Orientation.signs 21 0xa25121a07453954375a154a193814381a081a251a031903175a853a891a851a884a1a381938184318031) = box17503_9_gram1184_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0xa25121a07453954375a154a193814381a081a251a031903175a853a891a851a884a1a381938184318031 box17503_9_gram1184_run0_eq (run_from_eq row17503Orientation.signs 8 5 0xa25121a07453954375a154a193814381a081a251a031903175a8 box17503_9_gram1184_run8_eq (box17503_9_gram1184_run16_eq))

private def box17503_9_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1184_run16 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1184_left : Option (Grid 11) := box17503_9_gram1184_leftRows.map Grid.ofRows
private theorem box17503_9_gram1184_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1184_run16 0 0 1 10 (129358459992259) false = box17503_9_gram1184_left := by decide +kernel

private def box17503_9_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1184_run16 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1184_right : Option (Grid 11) := box17503_9_gram1184_rightRows.map Grid.ofRows
private theorem box17503_9_gram1184_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1184_run16 0 0 1 10 (129358459992259) true = box17503_9_gram1184_right := by decide +kernel

private def box17503_9_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1184_left.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084a94384a174a140a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1185_run0 : Option (Grid 11) := box17503_9_gram1185_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run0_eq : (box17503_9_gram1184_left.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084a94384a174a140a1a381a081a25121a0)) = box17503_9_gram1185_run0 := by decide +kernel

private def box17503_9_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run0.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084))).map Grid.toRows)
private def box17503_9_gram1185_run8 : Option (Grid 11) := box17503_9_gram1185_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run8_eq : (box17503_9_gram1185_run0.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084)) = box17503_9_gram1185_run8 := by decide +kernel

private def box17503_9_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run8.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285))).map Grid.toRows)
private def box17503_9_gram1185_run16 : Option (Grid 11) := box17503_9_gram1185_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run16_eq : (box17503_9_gram1185_run8.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285)) = box17503_9_gram1185_run16 := by decide +kernel

private def box17503_9_gram1185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run16.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943))).map Grid.toRows)
private def box17503_9_gram1185_run24 : Option (Grid 11) := box17503_9_gram1185_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run24_eq : (box17503_9_gram1185_run16.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943)) = box17503_9_gram1185_run24 := by decide +kernel

private def box17503_9_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run24.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a87296))).map Grid.toRows)
private def box17503_9_gram1185_run32 : Option (Grid 11) := box17503_9_gram1185_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run32_eq : (box17503_9_gram1185_run24.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a87296)) = box17503_9_gram1185_run32 := by decide +kernel

private def box17503_9_gram1185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run32.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251))).map Grid.toRows)
private def box17503_9_gram1185_run40 : Option (Grid 11) := box17503_9_gram1185_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run40_eq : (box17503_9_gram1185_run32.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251)) = box17503_9_gram1185_run40 := by decide +kernel

private def box17503_9_gram1185_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run40.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198))).map Grid.toRows)
private def box17503_9_gram1185_run48 : Option (Grid 11) := box17503_9_gram1185_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run48_eq : (box17503_9_gram1185_run40.bind (run row17503Orientation.signs 8 0x21a44293a25121808240324082a993a85198)) = box17503_9_gram1185_run48 := by decide +kernel

private def box17503_9_gram1185_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1185_run48.bind (run row17503Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box17503_9_gram1185_run56 : Option (Grid 11) := box17503_9_gram1185_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1185_run56_eq : (box17503_9_gram1185_run48.bind (run row17503Orientation.signs 1 0x21a4)) = box17503_9_gram1185_run56 := by decide +kernel

private theorem box17503_9_gram1185_run : box17503_9_gram1184_left.bind (run row17503Orientation.signs 57 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084a94384a174a140a1a381a081a25121a0) = box17503_9_gram1185_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084a94384a174a140a1a381a081a25121a0 box17503_9_gram1185_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084 box17503_9_gram1185_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285 box17503_9_gram1185_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943 box17503_9_gram1185_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a87296 box17503_9_gram1185_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251 box17503_9_gram1185_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x21a44293a25121808240324082a993a85198 box17503_9_gram1185_run48_eq (box17503_9_gram1185_run56_eq)))))))

def box17503_9_gram1185 : Tree 11 := .close 57 0x21a44293a25121808240324082a993a85198409842768295905292a142a1a2517251a9419180213064a932a995a893a872969762905292a1a9419180321095a8a943905292a17251425121a095a893a8a285a94375a1438182a093a851a850a89084a94384a174a140a1a381a081a25121a0
private theorem box17503_9_gram1185_checked : box17503_9_gram1185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1184_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1185_run (by decide +kernel)

private def box17503_9_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1184_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a850a891a4a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1186_run0 : Option (Grid 11) := box17503_9_gram1186_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run0_eq : (box17503_9_gram1184_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a850a891a4a94384a1a381a081a25121a0)) = box17503_9_gram1186_run0 := by decide +kernel

private def box17503_9_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a8))).map Grid.toRows)
private def box17503_9_gram1186_run8 : Option (Grid 11) := box17503_9_gram1186_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run8_eq : (box17503_9_gram1186_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a8)) = box17503_9_gram1186_run8 := by decide +kernel

private def box17503_9_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1))).map Grid.toRows)
private def box17503_9_gram1186_run16 : Option (Grid 11) := box17503_9_gram1186_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run16_eq : (box17503_9_gram1186_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1)) = box17503_9_gram1186_run16 := by decide +kernel

private def box17503_9_gram1186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1))).map Grid.toRows)
private def box17503_9_gram1186_run24 : Option (Grid 11) := box17503_9_gram1186_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run24_eq : (box17503_9_gram1186_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1)) = box17503_9_gram1186_run24 := by decide +kernel

private def box17503_9_gram1186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251))).map Grid.toRows)
private def box17503_9_gram1186_run32 : Option (Grid 11) := box17503_9_gram1186_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run32_eq : (box17503_9_gram1186_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251)) = box17503_9_gram1186_run32 := by decide +kernel

private def box17503_9_gram1186_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052))).map Grid.toRows)
private def box17503_9_gram1186_run40 : Option (Grid 11) := box17503_9_gram1186_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run40_eq : (box17503_9_gram1186_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052)) = box17503_9_gram1186_run40 := by decide +kernel

private def box17503_9_gram1186_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a2519180))).map Grid.toRows)
private def box17503_9_gram1186_run48 : Option (Grid 11) := box17503_9_gram1186_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run48_eq : (box17503_9_gram1186_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a2519180)) = box17503_9_gram1186_run48 := by decide +kernel

private def box17503_9_gram1186_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8))).map Grid.toRows)
private def box17503_9_gram1186_run56 : Option (Grid 11) := box17503_9_gram1186_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run56_eq : (box17503_9_gram1186_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8)) = box17503_9_gram1186_run56 := by decide +kernel

private def box17503_9_gram1186_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1186_run56.bind (run row17503Orientation.signs 2 0xa291a271))).map Grid.toRows)
private def box17503_9_gram1186_run64 : Option (Grid 11) := box17503_9_gram1186_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1186_run64_eq : (box17503_9_gram1186_run56.bind (run row17503Orientation.signs 2 0xa291a271)) = box17503_9_gram1186_run64 := by decide +kernel

private theorem box17503_9_gram1186_run : box17503_9_gram1184_right.bind (run row17503Orientation.signs 66 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a850a891a4a94384a1a381a081a25121a0) = box17503_9_gram1186_run64 :=
  run_from_eq row17503Orientation.signs 8 58 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a850a891a4a94384a1a381a081a25121a0 box17503_9_gram1186_run0_eq (run_from_eq row17503Orientation.signs 8 50 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a8 box17503_9_gram1186_run8_eq (run_from_eq row17503Orientation.signs 8 42 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1 box17503_9_gram1186_run16_eq (run_from_eq row17503Orientation.signs 8 34 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1 box17503_9_gram1186_run24_eq (run_from_eq row17503Orientation.signs 8 26 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251 box17503_9_gram1186_run32_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052 box17503_9_gram1186_run40_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a2519180 box17503_9_gram1186_run48_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a2717261a251a941918021306120321032a8 box17503_9_gram1186_run56_eq (box17503_9_gram1186_run64_eq))))))))

def box17503_9_gram1186 : Tree 11 := .close 66 0xa291a2717261a251a941918021306120321032a8519882a582956194905292a1a25191802130321064a995a832a882a582959052a251a94121a0918095a8905292a1a251a94121a0918095a8a9439052605292a1a25121a0918095a893a8a943905292a1938143819081a25121a095a891a851a850a891a4a94384a1a381a081a25121a0
private theorem box17503_9_gram1186_checked : box17503_9_gram1186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1184_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1186_run (by decide +kernel)

def box17503_9_gram1184 : Tree 11 := .split 21 0xa25121a07453954375a154a193814381a081a251a031903175a853a891a851a884a1a381938184318031 1 10 (129358459992259) box17503_9_gram1185 box17503_9_gram1186
private theorem box17503_9_gram1184_checked : box17503_9_gram1184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1182_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1184_run box17503_9_gram1184_left_eq box17503_9_gram1184_right_eq box17503_9_gram1185_checked box17503_9_gram1186_checked

def box17503_9_gram1182 : Tree 11 := .split 4 0xa251a94191a851a8 1 8 (161932018082701) box17503_9_gram1183 box17503_9_gram1184
private theorem box17503_9_gram1182_checked : box17503_9_gram1182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1181_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1182_run box17503_9_gram1182_left_eq box17503_9_gram1182_right_eq box17503_9_gram1183_checked box17503_9_gram1184_checked

private def box17503_9_gram1187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1181_right.bind (run row17503Orientation.signs 3 0xa25191a851a8))).map Grid.toRows)
private def box17503_9_gram1187_run0 : Option (Grid 11) := box17503_9_gram1187_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1187_run0_eq : (box17503_9_gram1181_right.bind (run row17503Orientation.signs 3 0xa25191a851a8)) = box17503_9_gram1187_run0 := by decide +kernel

private theorem box17503_9_gram1187_run : box17503_9_gram1181_right.bind (run row17503Orientation.signs 3 0xa25191a851a8) = box17503_9_gram1187_run0 :=
  box17503_9_gram1187_run0_eq

private def box17503_9_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1187_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1187_left : Option (Grid 11) := box17503_9_gram1187_leftRows.map Grid.ofRows
private theorem box17503_9_gram1187_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1187_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1187_left := by decide +kernel

private def box17503_9_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1187_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1187_right : Option (Grid 11) := box17503_9_gram1187_rightRows.map Grid.ofRows
private theorem box17503_9_gram1187_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1187_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1187_right := by decide +kernel

private def box17503_9_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1187_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_9_gram1188_run0 : Option (Grid 11) := box17503_9_gram1188_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1188_run0_eq : (box17503_9_gram1187_left.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031)) = box17503_9_gram1188_run0 := by decide +kernel

private def box17503_9_gram1188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1188_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a0))).map Grid.toRows)
private def box17503_9_gram1188_run8 : Option (Grid 11) := box17503_9_gram1188_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1188_run8_eq : (box17503_9_gram1188_run0.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a0)) = box17503_9_gram1188_run8 := by decide +kernel

private def box17503_9_gram1188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1188_run8.bind (run row17503Orientation.signs 7 0x809490a29052a2859285a9439543))).map Grid.toRows)
private def box17503_9_gram1188_run16 : Option (Grid 11) := box17503_9_gram1188_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1188_run16_eq : (box17503_9_gram1188_run8.bind (run row17503Orientation.signs 7 0x809490a29052a2859285a9439543)) = box17503_9_gram1188_run16 := by decide +kernel

private theorem box17503_9_gram1188_run : box17503_9_gram1187_left.bind (run row17503Orientation.signs 23 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031) = box17503_9_gram1188_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031 box17503_9_gram1188_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a0 box17503_9_gram1188_run8_eq (box17503_9_gram1188_run16_eq))

def box17503_9_gram1188 : Tree 11 := .close 23 0x809490a29052a2859285a943954382a0a28554a1a98193814381408182a053a851a850a8918484a1a381a0818031
private theorem box17503_9_gram1188_checked : box17503_9_gram1188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1187_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1188_run (by decide +kernel)

private def box17503_9_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1187_right.bind (run row17503Orientation.signs 8 0x82a093a8a285a943954354a19381438182a053a891a884a1a981a381a0818031))).map Grid.toRows)
private def box17503_9_gram1189_run0 : Option (Grid 11) := box17503_9_gram1189_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1189_run0_eq : (box17503_9_gram1187_right.bind (run row17503Orientation.signs 8 0x82a093a8a285a943954354a19381438182a053a891a884a1a981a381a0818031)) = box17503_9_gram1189_run0 := by decide +kernel

private def box17503_9_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1189_run0.bind (run row17503Orientation.signs 8 0x82a093a8a285a943954354a193814381))).map Grid.toRows)
private def box17503_9_gram1189_run8 : Option (Grid 11) := box17503_9_gram1189_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1189_run8_eq : (box17503_9_gram1189_run0.bind (run row17503Orientation.signs 8 0x82a093a8a285a943954354a193814381)) = box17503_9_gram1189_run8 := by decide +kernel

private theorem box17503_9_gram1189_run : box17503_9_gram1187_right.bind (run row17503Orientation.signs 16 0x82a093a8a285a943954354a19381438182a053a891a884a1a981a381a0818031) = box17503_9_gram1189_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x82a093a8a285a943954354a19381438182a053a891a884a1a981a381a0818031 box17503_9_gram1189_run0_eq (box17503_9_gram1189_run8_eq)

private def box17503_9_gram1189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1189_run8 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1189_left : Option (Grid 11) := box17503_9_gram1189_leftRows.map Grid.ofRows
private theorem box17503_9_gram1189_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1189_run8 0 0 8 10 (-79061787557319) false = box17503_9_gram1189_left := by decide +kernel

private def box17503_9_gram1189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1189_run8 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1189_right : Option (Grid 11) := box17503_9_gram1189_rightRows.map Grid.ofRows
private theorem box17503_9_gram1189_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1189_run8 0 0 8 10 (-79061787557319) true = box17503_9_gram1189_right := by decide +kernel

private def box17503_9_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1189_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a851a850a8a285a94384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1190_run0 : Option (Grid 11) := box17503_9_gram1190_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1190_run0_eq : (box17503_9_gram1189_left.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a851a850a8a285a94384a140a1a381a081)) = box17503_9_gram1190_run0 := by decide +kernel

private def box17503_9_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1190_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a8))).map Grid.toRows)
private def box17503_9_gram1190_run8 : Option (Grid 11) := box17503_9_gram1190_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1190_run8_eq : (box17503_9_gram1190_run0.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a8)) = box17503_9_gram1190_run8 := by decide +kernel

private def box17503_9_gram1190_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1190_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285))).map Grid.toRows)
private def box17503_9_gram1190_run16 : Option (Grid 11) := box17503_9_gram1190_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1190_run16_eq : (box17503_9_gram1190_run8.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285)) = box17503_9_gram1190_run16 := by decide +kernel

private def box17503_9_gram1190_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1190_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130))).map Grid.toRows)
private def box17503_9_gram1190_run24 : Option (Grid 11) := box17503_9_gram1190_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1190_run24_eq : (box17503_9_gram1190_run16.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130)) = box17503_9_gram1190_run24 := by decide +kernel

private def box17503_9_gram1190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1190_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a04184902130))).map Grid.toRows)
private def box17503_9_gram1190_run32 : Option (Grid 11) := box17503_9_gram1190_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1190_run32_eq : (box17503_9_gram1190_run24.bind (run row17503Orientation.signs 8 0x8094409390a2905292a140a14381a251a04184902130)) = box17503_9_gram1190_run32 := by decide +kernel

private def box17503_9_gram1190_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1190_run32.bind (run row17503Orientation.signs 3 0x8094409390a2))).map Grid.toRows)
private def box17503_9_gram1190_run40 : Option (Grid 11) := box17503_9_gram1190_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1190_run40_eq : (box17503_9_gram1190_run32.bind (run row17503Orientation.signs 3 0x8094409390a2)) = box17503_9_gram1190_run40 := by decide +kernel

private theorem box17503_9_gram1190_run : box17503_9_gram1189_left.bind (run row17503Orientation.signs 43 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a851a850a8a285a94384a140a1a381a081) = box17503_9_gram1190_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a851a850a8a285a94384a140a1a381a081 box17503_9_gram1190_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a8 box17503_9_gram1190_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285 box17503_9_gram1190_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130 box17503_9_gram1190_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x8094409390a2905292a140a14381a251a04184902130 box17503_9_gram1190_run32_eq (box17503_9_gram1190_run40_eq)))))

def box17503_9_gram1190 : Tree 11 := .close 43 0x8094409390a2905292a140a14381a251a0418490213093a840983294a943905292a142a12130321032a995a893a842988295a2859285a9434381425182a021a095a893a891a851a850a8a285a94384a140a1a381a081
private theorem box17503_9_gram1190_checked : box17503_9_gram1190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1189_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1190_run (by decide +kernel)

private def box17503_9_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1189_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a850a884a140a1a081))).map Grid.toRows)
private def box17503_9_gram1191_run0 : Option (Grid 11) := box17503_9_gram1191_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1191_run0_eq : (box17503_9_gram1189_right.bind (run row17503Orientation.signs 8 0x809490a29052a2859285a94382a095a850a884a140a1a081)) = box17503_9_gram1191_run0 := by decide +kernel

private def box17503_9_gram1191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1191_run0.bind (run row17503Orientation.signs 4 0x809490a29052a285))).map Grid.toRows)
private def box17503_9_gram1191_run8 : Option (Grid 11) := box17503_9_gram1191_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1191_run8_eq : (box17503_9_gram1191_run0.bind (run row17503Orientation.signs 4 0x809490a29052a285)) = box17503_9_gram1191_run8 := by decide +kernel

private theorem box17503_9_gram1191_run : box17503_9_gram1189_right.bind (run row17503Orientation.signs 12 0x809490a29052a2859285a94382a095a850a884a140a1a081) = box17503_9_gram1191_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a29052a2859285a94382a095a850a884a140a1a081 box17503_9_gram1191_run0_eq (box17503_9_gram1191_run8_eq)

def box17503_9_gram1191 : Tree 11 := .close 12 0x809490a29052a2859285a94382a095a850a884a140a1a081
private theorem box17503_9_gram1191_checked : box17503_9_gram1191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1189_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1191_run (by decide +kernel)

def box17503_9_gram1189 : Tree 11 := .split 16 0x82a093a8a285a943954354a19381438182a053a891a884a1a981a381a0818031 8 10 (-79061787557319) box17503_9_gram1190 box17503_9_gram1191
private theorem box17503_9_gram1189_checked : box17503_9_gram1189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1187_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1189_run box17503_9_gram1189_left_eq box17503_9_gram1189_right_eq box17503_9_gram1190_checked box17503_9_gram1191_checked

def box17503_9_gram1187 : Tree 11 := .split 3 0xa25191a851a8 1 8 (161932018082701) box17503_9_gram1188 box17503_9_gram1189
private theorem box17503_9_gram1187_checked : box17503_9_gram1187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1181_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1187_run box17503_9_gram1187_left_eq box17503_9_gram1187_right_eq box17503_9_gram1188_checked box17503_9_gram1189_checked

def box17503_9_gram1181 : Tree 11 := .split 0 0x0 8 10 (-85348871611687) box17503_9_gram1182 box17503_9_gram1187
private theorem box17503_9_gram1181_checked : box17503_9_gram1181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1180_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1181_run box17503_9_gram1181_left_eq box17503_9_gram1181_right_eq box17503_9_gram1182_checked box17503_9_gram1187_checked

private def box17503_9_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1180_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram1192_run0 : Option (Grid 11) := box17503_9_gram1192_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1192_run0_eq : (box17503_9_gram1180_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram1192_run0 := by decide +kernel

private theorem box17503_9_gram1192_run : box17503_9_gram1180_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram1192_run0 :=
  box17503_9_gram1192_run0_eq

private def box17503_9_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1192_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1192_left : Option (Grid 11) := box17503_9_gram1192_leftRows.map Grid.ofRows
private theorem box17503_9_gram1192_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1192_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1192_left := by decide +kernel

private def box17503_9_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1192_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1192_right : Option (Grid 11) := box17503_9_gram1192_rightRows.map Grid.ofRows
private theorem box17503_9_gram1192_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1192_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1192_right := by decide +kernel

private def box17503_9_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1192_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a981a381))).map Grid.toRows)
private def box17503_9_gram1193_run0 : Option (Grid 11) := box17503_9_gram1193_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1193_run0_eq : (box17503_9_gram1192_left.bind (run row17503Orientation.signs 8 0x903154a1938153a891a851a884a1a981a381)) = box17503_9_gram1193_run0 := by decide +kernel

private def box17503_9_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1193_run0.bind (run row17503Orientation.signs 1 0x9031))).map Grid.toRows)
private def box17503_9_gram1193_run8 : Option (Grid 11) := box17503_9_gram1193_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1193_run8_eq : (box17503_9_gram1193_run0.bind (run row17503Orientation.signs 1 0x9031)) = box17503_9_gram1193_run8 := by decide +kernel

private theorem box17503_9_gram1193_run : box17503_9_gram1192_left.bind (run row17503Orientation.signs 9 0x903154a1938153a891a851a884a1a981a381) = box17503_9_gram1193_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x903154a1938153a891a851a884a1a981a381 box17503_9_gram1193_run0_eq (box17503_9_gram1193_run8_eq)

private def box17503_9_gram1193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1193_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1193_left : Option (Grid 11) := box17503_9_gram1193_leftRows.map Grid.ofRows
private theorem box17503_9_gram1193_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1193_run8 0 0 1 8 (161932018082701) false = box17503_9_gram1193_left := by decide +kernel

private def box17503_9_gram1193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1193_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1193_right : Option (Grid 11) := box17503_9_gram1193_rightRows.map Grid.ofRows
private theorem box17503_9_gram1193_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1193_run8 0 0 1 8 (161932018082701) true = box17503_9_gram1193_right := by decide +kernel

private def box17503_9_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1193_left.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8718387a184a1a3819381a08190818031))).map Grid.toRows)
private def box17503_9_gram1194_run0 : Option (Grid 11) := box17503_9_gram1194_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run0_eq : (box17503_9_gram1193_left.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8718387a184a1a3819381a08190818031)) = box17503_9_gram1194_run0 := by decide +kernel

private def box17503_9_gram1194_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8))).map Grid.toRows)
private def box17503_9_gram1194_run8 : Option (Grid 11) := box17503_9_gram1194_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run8_eq : (box17503_9_gram1194_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8)) = box17503_9_gram1194_run8 := by decide +kernel

private def box17503_9_gram1194_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a0))).map Grid.toRows)
private def box17503_9_gram1194_run16 : Option (Grid 11) := box17503_9_gram1194_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run16_eq : (box17503_9_gram1194_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a0)) = box17503_9_gram1194_run16 := by decide +kernel

private def box17503_9_gram1194_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a1))).map Grid.toRows)
private def box17503_9_gram1194_run24 : Option (Grid 11) := box17503_9_gram1194_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run24_eq : (box17503_9_gram1194_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a1)) = box17503_9_gram1194_run24 := by decide +kernel

private def box17503_9_gram1194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a89052))).map Grid.toRows)
private def box17503_9_gram1194_run32 : Option (Grid 11) := box17503_9_gram1194_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run32_eq : (box17503_9_gram1194_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a89052)) = box17503_9_gram1194_run32 := by decide +kernel

private def box17503_9_gram1194_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052))).map Grid.toRows)
private def box17503_9_gram1194_run40 : Option (Grid 11) := box17503_9_gram1194_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run40_eq : (box17503_9_gram1194_run32.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052)) = box17503_9_gram1194_run40 := by decide +kernel

private def box17503_9_gram1194_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a8))).map Grid.toRows)
private def box17503_9_gram1194_run48 : Option (Grid 11) := box17503_9_gram1194_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run48_eq : (box17503_9_gram1194_run40.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a8)) = box17503_9_gram1194_run48 := by decide +kernel

private def box17503_9_gram1194_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a851988295))).map Grid.toRows)
private def box17503_9_gram1194_run56 : Option (Grid 11) := box17503_9_gram1194_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run56_eq : (box17503_9_gram1194_run48.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a851988295)) = box17503_9_gram1194_run56 := by decide +kernel

private def box17503_9_gram1194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run56.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251))).map Grid.toRows)
private def box17503_9_gram1194_run64 : Option (Grid 11) := box17503_9_gram1194_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run64_eq : (box17503_9_gram1194_run56.bind (run row17503Orientation.signs 8 0xa291a2717261a28021306120321082a932a993a86194a251)) = box17503_9_gram1194_run64 := by decide +kernel

private def box17503_9_gram1194_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1194_run64.bind (run row17503Orientation.signs 4 0xa291a2717261a280))).map Grid.toRows)
private def box17503_9_gram1194_run72 : Option (Grid 11) := box17503_9_gram1194_run72Rows.map Grid.ofRows
private theorem box17503_9_gram1194_run72_eq : (box17503_9_gram1194_run64.bind (run row17503Orientation.signs 4 0xa291a2717261a280)) = box17503_9_gram1194_run72 := by decide +kernel

private theorem box17503_9_gram1194_run : box17503_9_gram1193_left.bind (run row17503Orientation.signs 76 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8718387a184a1a3819381a08190818031) = box17503_9_gram1194_run72 :=
  run_from_eq row17503Orientation.signs 8 68 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8718387a184a1a3819381a08190818031 box17503_9_gram1194_run0_eq (run_from_eq row17503Orientation.signs 8 60 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8 box17503_9_gram1194_run8_eq (run_from_eq row17503Orientation.signs 8 52 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a0 box17503_9_gram1194_run16_eq (run_from_eq row17503Orientation.signs 8 44 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a1 box17503_9_gram1194_run24_eq (run_from_eq row17503Orientation.signs 8 36 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a89052 box17503_9_gram1194_run32_eq (run_from_eq row17503Orientation.signs 8 28 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052 box17503_9_gram1194_run40_eq (run_from_eq row17503Orientation.signs 8 20 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a8 box17503_9_gram1194_run48_eq (run_from_eq row17503Orientation.signs 8 12 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a851988295 box17503_9_gram1194_run56_eq (run_from_eq row17503Orientation.signs 8 4 0xa291a2717261a28021306120321082a932a993a86194a251 box17503_9_gram1194_run64_eq (box17503_9_gram1194_run72_eq)))))))))

def box17503_9_gram1194 : Tree 11 := .close 76 0xa291a2717261a28021306120321082a932a993a86194a251a94191802130321064a932a8519882959052605292a1a251a9419180213095a832a8519882959052a941918095a89052a941918095a89052a941918095a8905292a1a9419180321095a8a943905292a19381908121a09180a285905292a182a095a8a94395434381a251215051a850a8718387a184a1a3819381a08190818031
private theorem box17503_9_gram1194_checked : box17503_9_gram1194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1193_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1194_run (by decide +kernel)

private def box17503_9_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1193_right.bind (run row17503Orientation.signs 8 0x5198938195a891a89543a9814381a08184318031))).map Grid.toRows)
private def box17503_9_gram1195_run0 : Option (Grid 11) := box17503_9_gram1195_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1195_run0_eq : (box17503_9_gram1193_right.bind (run row17503Orientation.signs 8 0x5198938195a891a89543a9814381a08184318031)) = box17503_9_gram1195_run0 := by decide +kernel

private def box17503_9_gram1195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1195_run0.bind (run row17503Orientation.signs 2 0x51989381))).map Grid.toRows)
private def box17503_9_gram1195_run8 : Option (Grid 11) := box17503_9_gram1195_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1195_run8_eq : (box17503_9_gram1195_run0.bind (run row17503Orientation.signs 2 0x51989381)) = box17503_9_gram1195_run8 := by decide +kernel

private theorem box17503_9_gram1195_run : box17503_9_gram1193_right.bind (run row17503Orientation.signs 10 0x5198938195a891a89543a9814381a08184318031) = box17503_9_gram1195_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x5198938195a891a89543a9814381a08184318031 box17503_9_gram1195_run0_eq (box17503_9_gram1195_run8_eq)

private def box17503_9_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1195_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1195_left : Option (Grid 11) := box17503_9_gram1195_leftRows.map Grid.ofRows
private theorem box17503_9_gram1195_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1195_run8 0 0 1 10 (141932628100995) false = box17503_9_gram1195_left := by decide +kernel

private def box17503_9_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1195_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1195_right : Option (Grid 11) := box17503_9_gram1195_rightRows.map Grid.ofRows
private theorem box17503_9_gram1195_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1195_run8 0 0 1 10 (141932628100995) true = box17503_9_gram1195_right := by decide +kernel

private def box17503_9_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1195_left.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a851a8718387a184a140a1a381a251a941))).map Grid.toRows)
private def box17503_9_gram1196_run0 : Option (Grid 11) := box17503_9_gram1196_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1196_run0_eq : (box17503_9_gram1195_left.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a851a8718387a184a140a1a381a251a941)) = box17503_9_gram1196_run0 := by decide +kernel

private def box17503_9_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1196_run0.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a8))).map Grid.toRows)
private def box17503_9_gram1196_run8 : Option (Grid 11) := box17503_9_gram1196_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1196_run8_eq : (box17503_9_gram1196_run0.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a8)) = box17503_9_gram1196_run8 := by decide +kernel

private def box17503_9_gram1196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1196_run8.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943))).map Grid.toRows)
private def box17503_9_gram1196_run16 : Option (Grid 11) := box17503_9_gram1196_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1196_run16_eq : (box17503_9_gram1196_run8.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943)) = box17503_9_gram1196_run16 := by decide +kernel

private def box17503_9_gram1196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1196_run16.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285))).map Grid.toRows)
private def box17503_9_gram1196_run24 : Option (Grid 11) := box17503_9_gram1196_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1196_run24_eq : (box17503_9_gram1196_run16.bind (run row17503Orientation.signs 8 0x8295a28592a18295a28592a18295a285)) = box17503_9_gram1196_run24 := by decide +kernel

private theorem box17503_9_gram1196_run : box17503_9_gram1195_left.bind (run row17503Orientation.signs 32 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a851a8718387a184a140a1a381a251a941) = box17503_9_gram1196_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a851a8718387a184a140a1a381a251a941 box17503_9_gram1196_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a8 box17503_9_gram1196_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943 box17503_9_gram1196_run16_eq (box17503_9_gram1196_run24_eq)))

private def box17503_9_gram1196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1196_run24 0 0 8 10 (-91635955666055) false).map Grid.toRows)
private def box17503_9_gram1196_left : Option (Grid 11) := box17503_9_gram1196_leftRows.map Grid.ofRows
private theorem box17503_9_gram1196_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1196_run24 0 0 8 10 (-91635955666055) false = box17503_9_gram1196_left := by decide +kernel

private def box17503_9_gram1196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1196_run24 0 0 8 10 (-91635955666055) true).map Grid.toRows)
private def box17503_9_gram1196_right : Option (Grid 11) := box17503_9_gram1196_rightRows.map Grid.ofRows
private theorem box17503_9_gram1196_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1196_run24 0 0 8 10 (-91635955666055) true = box17503_9_gram1196_right := by decide +kernel

private def box17503_9_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1196_left.bind (run row17503Orientation.signs 8 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a851a88295a2857183a94387a192a1a381))).map Grid.toRows)
private def box17503_9_gram1197_run0 : Option (Grid 11) := box17503_9_gram1197_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1197_run0_eq : (box17503_9_gram1196_left.bind (run row17503Orientation.signs 8 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a851a88295a2857183a94387a192a1a381)) = box17503_9_gram1197_run0 := by decide +kernel

private def box17503_9_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1197_run0.bind (run row17503Orientation.signs 8 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a8))).map Grid.toRows)
private def box17503_9_gram1197_run8 : Option (Grid 11) := box17503_9_gram1197_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1197_run8_eq : (box17503_9_gram1197_run0.bind (run row17503Orientation.signs 8 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a8)) = box17503_9_gram1197_run8 := by decide +kernel

private def box17503_9_gram1197_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1197_run8.bind (run row17503Orientation.signs 8 0x715275a1726121306120321032a8519882a582956194605292a16571a251))).map Grid.toRows)
private def box17503_9_gram1197_run16 : Option (Grid 11) := box17503_9_gram1197_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1197_run16_eq : (box17503_9_gram1197_run8.bind (run row17503Orientation.signs 8 0x715275a1726121306120321032a8519882a582956194605292a16571a251)) = box17503_9_gram1197_run16 := by decide +kernel

private def box17503_9_gram1197_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1197_run16.bind (run row17503Orientation.signs 7 0x715275a1726121306120321032a8))).map Grid.toRows)
private def box17503_9_gram1197_run24 : Option (Grid 11) := box17503_9_gram1197_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1197_run24_eq : (box17503_9_gram1197_run16.bind (run row17503Orientation.signs 7 0x715275a1726121306120321032a8)) = box17503_9_gram1197_run24 := by decide +kernel

private theorem box17503_9_gram1197_run : box17503_9_gram1196_left.bind (run row17503Orientation.signs 31 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a851a88295a2857183a94387a192a1a381) = box17503_9_gram1197_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a851a88295a2857183a94387a192a1a381 box17503_9_gram1197_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a8 box17503_9_gram1197_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x715275a1726121306120321032a8519882a582956194605292a16571a251 box17503_9_gram1197_run16_eq (box17503_9_gram1197_run24_eq)))

def box17503_9_gram1197 : Tree 11 := .close 31 0x715275a1726121306120321032a8519882a582956194605292a16571a2515031213064a995a853a832a891a861a851a88295a2857183a94387a192a1a381
private theorem box17503_9_gram1197_checked : box17503_9_gram1197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1196_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1197_run (by decide +kernel)

private def box17503_9_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1196_right.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a251213095a832a851a850a8a285a943a381a081))).map Grid.toRows)
private def box17503_9_gram1198_run0 : Option (Grid 11) := box17503_9_gram1198_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1198_run0_eq : (box17503_9_gram1196_right.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a251213095a832a851a850a8a285a943a381a081)) = box17503_9_gram1198_run0 := by decide +kernel

private def box17503_9_gram1198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1198_run0.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a2512130))).map Grid.toRows)
private def box17503_9_gram1198_run8 : Option (Grid 11) := box17503_9_gram1198_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1198_run8_eq : (box17503_9_gram1198_run0.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a2512130)) = box17503_9_gram1198_run8 := by decide +kernel

private def box17503_9_gram1198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1198_run8.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a9418231918021306120321032a8))).map Grid.toRows)
private def box17503_9_gram1198_run16 : Option (Grid 11) := box17503_9_gram1198_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1198_run16_eq : (box17503_9_gram1198_run8.bind (run row17503Orientation.signs 8 0xa2919281a2717261a251a9418231918021306120321032a8)) = box17503_9_gram1198_run16 := by decide +kernel

private def box17503_9_gram1198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1198_run16.bind (run row17503Orientation.signs 4 0xa2919281a2717261))).map Grid.toRows)
private def box17503_9_gram1198_run24 : Option (Grid 11) := box17503_9_gram1198_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1198_run24_eq : (box17503_9_gram1198_run16.bind (run row17503Orientation.signs 4 0xa2919281a2717261)) = box17503_9_gram1198_run24 := by decide +kernel

private theorem box17503_9_gram1198_run : box17503_9_gram1196_right.bind (run row17503Orientation.signs 28 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a251213095a832a851a850a8a285a943a381a081) = box17503_9_gram1198_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a251213095a832a851a850a8a285a943a381a081 box17503_9_gram1198_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a2512130 box17503_9_gram1198_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa2919281a2717261a251a9418231918021306120321032a8 box17503_9_gram1198_run16_eq (box17503_9_gram1198_run24_eq)))

def box17503_9_gram1198 : Tree 11 := .close 28 0xa2919281a2717261a251a9418231918021306120321032a882a582959052605292a19081a251213095a832a851a850a8a285a943a381a081
private theorem box17503_9_gram1198_checked : box17503_9_gram1198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1196_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1198_run (by decide +kernel)

def box17503_9_gram1196 : Tree 11 := .split 32 0x8295a28592a18295a28592a18295a285619492a1a251215064a995a88295a943504375a154a192a14381408195a853a851a8718387a184a140a1a381a251a941 8 10 (-91635955666055) box17503_9_gram1197 box17503_9_gram1198
private theorem box17503_9_gram1196_checked : box17503_9_gram1196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1195_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1196_run box17503_9_gram1196_left_eq box17503_9_gram1196_right_eq box17503_9_gram1197_checked box17503_9_gram1198_checked

private def box17503_9_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1195_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a850a891a451a4504340a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1199_run0 : Option (Grid 11) := box17503_9_gram1199_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1199_run0_eq : (box17503_9_gram1195_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a850a891a451a4504340a1a381a081a941)) = box17503_9_gram1199_run0 := by decide +kernel

private def box17503_9_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1199_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a8))).map Grid.toRows)
private def box17503_9_gram1199_run8 : Option (Grid 11) := box17503_9_gram1199_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1199_run8_eq : (box17503_9_gram1199_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a8)) = box17503_9_gram1199_run8 := by decide +kernel

private def box17503_9_gram1199_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1199_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a1))).map Grid.toRows)
private def box17503_9_gram1199_run16 : Option (Grid 11) := box17503_9_gram1199_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1199_run16_eq : (box17503_9_gram1199_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a1)) = box17503_9_gram1199_run16 := by decide +kernel

private def box17503_9_gram1199_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1199_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1))).map Grid.toRows)
private def box17503_9_gram1199_run24 : Option (Grid 11) := box17503_9_gram1199_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1199_run24_eq : (box17503_9_gram1199_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1)) = box17503_9_gram1199_run24 := by decide +kernel

private def box17503_9_gram1199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1199_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180213061203210))).map Grid.toRows)
private def box17503_9_gram1199_run32 : Option (Grid 11) := box17503_9_gram1199_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1199_run32_eq : (box17503_9_gram1199_run24.bind (run row17503Orientation.signs 8 0xa291a2717261a251a9419180213061203210)) = box17503_9_gram1199_run32 := by decide +kernel

private def box17503_9_gram1199_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1199_run32.bind (run row17503Orientation.signs 1 0xa291))).map Grid.toRows)
private def box17503_9_gram1199_run40 : Option (Grid 11) := box17503_9_gram1199_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1199_run40_eq : (box17503_9_gram1199_run32.bind (run row17503Orientation.signs 1 0xa291)) = box17503_9_gram1199_run40 := by decide +kernel

private theorem box17503_9_gram1199_run : box17503_9_gram1195_right.bind (run row17503Orientation.signs 41 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a850a891a451a4504340a1a381a081a941) = box17503_9_gram1199_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a850a891a451a4504340a1a381a081a941 box17503_9_gram1199_run0_eq (run_from_eq row17503Orientation.signs 8 25 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a8 box17503_9_gram1199_run8_eq (run_from_eq row17503Orientation.signs 8 17 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a1 box17503_9_gram1199_run16_eq (run_from_eq row17503Orientation.signs 8 9 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1 box17503_9_gram1199_run24_eq (run_from_eq row17503Orientation.signs 8 1 0xa291a2717261a251a9419180213061203210 box17503_9_gram1199_run32_eq (box17503_9_gram1199_run40_eq)))))

def box17503_9_gram1199 : Tree 11 := .close 41 0xa291a2717261a251a941918021306120321032a882a58295a28561949052605292a1a2512130321064a995a88295329592a19381a251a941215095a853a891a851a850a891a451a4504340a1a381a081a941
private theorem box17503_9_gram1199_checked : box17503_9_gram1199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1195_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1199_run (by decide +kernel)

def box17503_9_gram1195 : Tree 11 := .split 10 0x5198938195a891a89543a9814381a08184318031 1 10 (141932628100995) box17503_9_gram1196 box17503_9_gram1199
private theorem box17503_9_gram1195_checked : box17503_9_gram1195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1193_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1195_run box17503_9_gram1195_left_eq box17503_9_gram1195_right_eq box17503_9_gram1196_checked box17503_9_gram1199_checked

def box17503_9_gram1193 : Tree 11 := .split 9 0x903154a1938153a891a851a884a1a981a381 1 8 (161932018082701) box17503_9_gram1194 box17503_9_gram1195
private theorem box17503_9_gram1193_checked : box17503_9_gram1193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1192_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1193_run box17503_9_gram1193_left_eq box17503_9_gram1193_right_eq box17503_9_gram1194_checked box17503_9_gram1195_checked

private def box17503_9_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1192_right.bind (run row17503Orientation.signs 6 0x90319381a251a94191a851a8))).map Grid.toRows)
private def box17503_9_gram1200_run0 : Option (Grid 11) := box17503_9_gram1200_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1200_run0_eq : (box17503_9_gram1192_right.bind (run row17503Orientation.signs 6 0x90319381a251a94191a851a8)) = box17503_9_gram1200_run0 := by decide +kernel

private theorem box17503_9_gram1200_run : box17503_9_gram1192_right.bind (run row17503Orientation.signs 6 0x90319381a251a94191a851a8) = box17503_9_gram1200_run0 :=
  box17503_9_gram1200_run0_eq

private def box17503_9_gram1200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1200_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram1200_left : Option (Grid 11) := box17503_9_gram1200_leftRows.map Grid.ofRows
private theorem box17503_9_gram1200_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1200_run0 0 0 1 8 (161932018082701) false = box17503_9_gram1200_left := by decide +kernel

private def box17503_9_gram1200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1200_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram1200_right : Option (Grid 11) := box17503_9_gram1200_rightRows.map Grid.ofRows
private theorem box17503_9_gram1200_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1200_run0 0 0 1 8 (161932018082701) true = box17503_9_gram1200_right := by decide +kernel

private def box17503_9_gram1201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1200_left.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a850a8908484a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram1201_run0 : Option (Grid 11) := box17503_9_gram1201_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1201_run0_eq : (box17503_9_gram1200_left.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a850a8908484a140a1a3819381a0818031)) = box17503_9_gram1201_run0 := by decide +kernel

private def box17503_9_gram1201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1201_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a8))).map Grid.toRows)
private def box17503_9_gram1201_run8 : Option (Grid 11) := box17503_9_gram1201_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1201_run8_eq : (box17503_9_gram1201_run0.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a8)) = box17503_9_gram1201_run8 := by decide +kernel

private def box17503_9_gram1201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1201_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8))).map Grid.toRows)
private def box17503_9_gram1201_run16 : Option (Grid 11) := box17503_9_gram1201_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1201_run16_eq : (box17503_9_gram1201_run8.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8)) = box17503_9_gram1201_run16 := by decide +kernel

private def box17503_9_gram1201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1201_run16.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a29052))).map Grid.toRows)
private def box17503_9_gram1201_run24 : Option (Grid 11) := box17503_9_gram1201_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1201_run24_eq : (box17503_9_gram1201_run16.bind (run row17503Orientation.signs 8 0x809490a2a9419180a285928591a29052)) = box17503_9_gram1201_run24 := by decide +kernel

private theorem box17503_9_gram1201_run : box17503_9_gram1200_left.bind (run row17503Orientation.signs 32 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a850a8908484a140a1a3819381a0818031) = box17503_9_gram1201_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a850a8908484a140a1a3819381a0818031 box17503_9_gram1201_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a8 box17503_9_gram1201_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8 box17503_9_gram1201_run16_eq (box17503_9_gram1201_run24_eq)))

def box17503_9_gram1201 : Tree 11 := .close 32 0x809490a2a9419180a285928591a2905282a021a0a2859285a94382a095a893a8a285a943954354a14381908182a053a850a8908484a140a1a3819381a0818031
private theorem box17503_9_gram1201_checked : box17503_9_gram1201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1200_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1201_run (by decide +kernel)

private def box17503_9_gram1202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1200_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a19381438153a891a851a884a150a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram1202_run0 : Option (Grid 11) := box17503_9_gram1202_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1202_run0_eq : (box17503_9_gram1200_right.bind (run row17503Orientation.signs 8 0x93a8a943954354a19381438153a891a851a884a150a1a381a08184318031)) = box17503_9_gram1202_run0 := by decide +kernel

private def box17503_9_gram1202_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1202_run0.bind (run row17503Orientation.signs 7 0x93a8a943954354a19381438153a8))).map Grid.toRows)
private def box17503_9_gram1202_run8 : Option (Grid 11) := box17503_9_gram1202_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1202_run8_eq : (box17503_9_gram1202_run0.bind (run row17503Orientation.signs 7 0x93a8a943954354a19381438153a8)) = box17503_9_gram1202_run8 := by decide +kernel

private theorem box17503_9_gram1202_run : box17503_9_gram1200_right.bind (run row17503Orientation.signs 15 0x93a8a943954354a19381438153a891a851a884a150a1a381a08184318031) = box17503_9_gram1202_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a943954354a19381438153a891a851a884a150a1a381a08184318031 box17503_9_gram1202_run0_eq (box17503_9_gram1202_run8_eq)

private def box17503_9_gram1202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1202_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1202_left : Option (Grid 11) := box17503_9_gram1202_leftRows.map Grid.ofRows
private theorem box17503_9_gram1202_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1202_run8 0 0 1 10 (141932628100995) false = box17503_9_gram1202_left := by decide +kernel

private def box17503_9_gram1202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1202_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1202_right : Option (Grid 11) := box17503_9_gram1202_rightRows.map Grid.ofRows
private theorem box17503_9_gram1202_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1202_run8 0 0 1 10 (141932628100995) true = box17503_9_gram1202_right := by decide +kernel

private def box17503_9_gram1203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1202_left.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a851a850a8a94384a140a1a381a081a251))).map Grid.toRows)
private def box17503_9_gram1203_run0 : Option (Grid 11) := box17503_9_gram1203_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1203_run0_eq : (box17503_9_gram1202_left.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a851a850a8a94384a140a1a381a081a251)) = box17503_9_gram1203_run0 := by decide +kernel

private def box17503_9_gram1203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1203_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a8))).map Grid.toRows)
private def box17503_9_gram1203_run8 : Option (Grid 11) := box17503_9_gram1203_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1203_run8_eq : (box17503_9_gram1203_run0.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a8)) = box17503_9_gram1203_run8 := by decide +kernel

private def box17503_9_gram1203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1203_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043))).map Grid.toRows)
private def box17503_9_gram1203_run16 : Option (Grid 11) := box17503_9_gram1203_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1203_run16_eq : (box17503_9_gram1203_run8.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043)) = box17503_9_gram1203_run16 := by decide +kernel

private def box17503_9_gram1203_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1203_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a8))).map Grid.toRows)
private def box17503_9_gram1203_run24 : Option (Grid 11) := box17503_9_gram1203_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1203_run24_eq : (box17503_9_gram1203_run16.bind (run row17503Orientation.signs 8 0x409880944093905292a1a251502191802130321093a832a8)) = box17503_9_gram1203_run24 := by decide +kernel

private def box17503_9_gram1203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1203_run24.bind (run row17503Orientation.signs 4 0x4098809440939052))).map Grid.toRows)
private def box17503_9_gram1203_run32 : Option (Grid 11) := box17503_9_gram1203_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1203_run32_eq : (box17503_9_gram1203_run24.bind (run row17503Orientation.signs 4 0x4098809440939052)) = box17503_9_gram1203_run32 := by decide +kernel

private theorem box17503_9_gram1203_run : box17503_9_gram1202_left.bind (run row17503Orientation.signs 36 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a851a850a8a94384a140a1a381a081a251) = box17503_9_gram1203_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a851a850a8a94384a140a1a381a081a251 box17503_9_gram1203_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a8 box17503_9_gram1203_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043 box17503_9_gram1203_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x409880944093905292a1a251502191802130321093a832a8 box17503_9_gram1203_run24_eq (box17503_9_gram1203_run32_eq))))

def box17503_9_gram1203 : Tree 11 := .close 36 0x409880944093905292a1a251502191802130321093a832a88295a28582a021a095a8a285a9439043905292a14381a25182a021a095a893a851a850a8a94384a140a1a381a081a251
private theorem box17503_9_gram1203_checked : box17503_9_gram1203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1202_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1203_run (by decide +kernel)

private def box17503_9_gram1204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1202_right.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a851a850a87183a94387a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram1204_run0 : Option (Grid 11) := box17503_9_gram1204_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run0_eq : (box17503_9_gram1202_right.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a851a850a87183a94387a184a1a381a081)) = box17503_9_gram1204_run0 := by decide +kernel

private def box17503_9_gram1204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1204_run0.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a8))).map Grid.toRows)
private def box17503_9_gram1204_run8 : Option (Grid 11) := box17503_9_gram1204_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run8_eq : (box17503_9_gram1204_run0.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a8)) = box17503_9_gram1204_run8 := by decide +kernel

private def box17503_9_gram1204_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1204_run8.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943))).map Grid.toRows)
private def box17503_9_gram1204_run16 : Option (Grid 11) := box17503_9_gram1204_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run16_eq : (box17503_9_gram1204_run8.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943)) = box17503_9_gram1204_run16 := by decide +kernel

private def box17503_9_gram1204_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1204_run16.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194))).map Grid.toRows)
private def box17503_9_gram1204_run24 : Option (Grid 11) := box17503_9_gram1204_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run24_eq : (box17503_9_gram1204_run16.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194)) = box17503_9_gram1204_run24 := by decide +kernel

private def box17503_9_gram1204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1204_run24.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a941))).map Grid.toRows)
private def box17503_9_gram1204_run32 : Option (Grid 11) := box17503_9_gram1204_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run32_eq : (box17503_9_gram1204_run24.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a941)) = box17503_9_gram1204_run32 := by decide +kernel

private def box17503_9_gram1204_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1204_run32.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120))).map Grid.toRows)
private def box17503_9_gram1204_run40 : Option (Grid 11) := box17503_9_gram1204_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run40_eq : (box17503_9_gram1204_run32.bind (run row17503Orientation.signs 8 0xa2919281a27172618231a921a280918021306120)) = box17503_9_gram1204_run40 := by decide +kernel

private def box17503_9_gram1204_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1204_run40.bind (run row17503Orientation.signs 2 0xa2919281))).map Grid.toRows)
private def box17503_9_gram1204_run48 : Option (Grid 11) := box17503_9_gram1204_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1204_run48_eq : (box17503_9_gram1204_run40.bind (run row17503Orientation.signs 2 0xa2919281)) = box17503_9_gram1204_run48 := by decide +kernel

private theorem box17503_9_gram1204_run : box17503_9_gram1202_right.bind (run row17503Orientation.signs 50 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a851a850a87183a94387a184a1a381a081) = box17503_9_gram1204_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a851a850a87183a94387a184a1a381a081 box17503_9_gram1204_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a8 box17503_9_gram1204_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943 box17503_9_gram1204_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194 box17503_9_gram1204_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a941 box17503_9_gram1204_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa2919281a27172618231a921a280918021306120 box17503_9_gram1204_run40_eq (box17503_9_gram1204_run48_eq))))))

def box17503_9_gram1204 : Tree 11 := .close 50 0xa2919281a27172618231a921a280918021306120321082a932a89052605292a1a251a94191802180213032a86598509882956194905292a1918064a995a882a591a4a943905292a143819081a251215095a893a851a850a87183a94387a184a1a381a081
private theorem box17503_9_gram1204_checked : box17503_9_gram1204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1202_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1204_run (by decide +kernel)

def box17503_9_gram1202 : Tree 11 := .split 15 0x93a8a943954354a19381438153a891a851a884a150a1a381a08184318031 1 10 (141932628100995) box17503_9_gram1203 box17503_9_gram1204
private theorem box17503_9_gram1202_checked : box17503_9_gram1202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1200_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1202_run box17503_9_gram1202_left_eq box17503_9_gram1202_right_eq box17503_9_gram1203_checked box17503_9_gram1204_checked

def box17503_9_gram1200 : Tree 11 := .split 6 0x90319381a251a94191a851a8 1 8 (161932018082701) box17503_9_gram1201 box17503_9_gram1202
private theorem box17503_9_gram1200_checked : box17503_9_gram1200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1192_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1200_run box17503_9_gram1200_left_eq box17503_9_gram1200_right_eq box17503_9_gram1201_checked box17503_9_gram1202_checked

def box17503_9_gram1192 : Tree 11 := .split 2 0x91a451a4 8 10 (-85348871611687) box17503_9_gram1193 box17503_9_gram1200
private theorem box17503_9_gram1192_checked : box17503_9_gram1192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1180_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1192_run box17503_9_gram1192_left_eq box17503_9_gram1192_right_eq box17503_9_gram1193_checked box17503_9_gram1200_checked

def box17503_9_gram1180 : Tree 11 := .split 0 0x0 1 10 (135645544046627) box17503_9_gram1181 box17503_9_gram1192
theorem box17503_9_gram1180_checked : box17503_9_gram1180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1179_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1180_run box17503_9_gram1180_left_eq box17503_9_gram1180_right_eq box17503_9_gram1181_checked box17503_9_gram1192_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
