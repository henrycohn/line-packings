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
private def box17503_9_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1100_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram1118_run0 : Option (Grid 11) := box17503_9_gram1118_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1118_run0_eq : (box17503_9_gram1100_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram1118_run0 := by decide +kernel

private theorem box17503_9_gram1118_run : box17503_9_gram1100_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram1118_run0 :=
  box17503_9_gram1118_run0_eq

private def box17503_9_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1118_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1118_left : Option (Grid 11) := box17503_9_gram1118_leftRows.map Grid.ofRows
private theorem box17503_9_gram1118_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1118_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1118_left := by decide +kernel

private def box17503_9_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1118_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1118_right : Option (Grid 11) := box17503_9_gram1118_rightRows.map Grid.ofRows
private theorem box17503_9_gram1118_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1118_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1118_right := by decide +kernel

private def box17503_9_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1118_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_9_gram1119_run0 : Option (Grid 11) := box17503_9_gram1119_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1119_run0_eq : (box17503_9_gram1118_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_9_gram1119_run0 := by decide +kernel

private theorem box17503_9_gram1119_run : box17503_9_gram1118_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_9_gram1119_run0 :=
  box17503_9_gram1119_run0_eq

private def box17503_9_gram1119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1119_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1119_left : Option (Grid 11) := box17503_9_gram1119_leftRows.map Grid.ofRows
private theorem box17503_9_gram1119_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1119_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1119_left := by decide +kernel

private def box17503_9_gram1119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1119_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1119_right : Option (Grid 11) := box17503_9_gram1119_rightRows.map Grid.ofRows
private theorem box17503_9_gram1119_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1119_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1119_right := by decide +kernel

private def box17503_9_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1119_left.bind (run row17503Orientation.signs 5 0x903151a8a38193818031))).map Grid.toRows)
private def box17503_9_gram1120_run0 : Option (Grid 11) := box17503_9_gram1120_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1120_run0_eq : (box17503_9_gram1119_left.bind (run row17503Orientation.signs 5 0x903151a8a38193818031)) = box17503_9_gram1120_run0 := by decide +kernel

private theorem box17503_9_gram1120_run : box17503_9_gram1119_left.bind (run row17503Orientation.signs 5 0x903151a8a38193818031) = box17503_9_gram1120_run0 :=
  box17503_9_gram1120_run0_eq

private def box17503_9_gram1120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1120_run0 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1120_left : Option (Grid 11) := box17503_9_gram1120_leftRows.map Grid.ofRows
private theorem box17503_9_gram1120_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1120_run0 0 0 1 10 (116784291883524) false = box17503_9_gram1120_left := by decide +kernel

private def box17503_9_gram1120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1120_run0 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1120_right : Option (Grid 11) := box17503_9_gram1120_rightRows.map Grid.ofRows
private theorem box17503_9_gram1120_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1120_run0 0 0 1 10 (116784291883524) true = box17503_9_gram1120_right := by decide +kernel

private def box17503_9_gram1121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1120_left.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a897a184a140a1a381a081a251a941a031))).map Grid.toRows)
private def box17503_9_gram1121_run0 : Option (Grid 11) := box17503_9_gram1121_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run0_eq : (box17503_9_gram1120_left.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a897a184a140a1a381a081a251a941a031)) = box17503_9_gram1121_run0 := by decide +kernel

private def box17503_9_gram1121_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1121_run0.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a8))).map Grid.toRows)
private def box17503_9_gram1121_run8 : Option (Grid 11) := box17503_9_gram1121_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run8_eq : (box17503_9_gram1121_run0.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a8)) = box17503_9_gram1121_run8 := by decide +kernel

private def box17503_9_gram1121_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1121_run8.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a943))).map Grid.toRows)
private def box17503_9_gram1121_run16 : Option (Grid 11) := box17503_9_gram1121_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run16_eq : (box17503_9_gram1121_run8.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a943)) = box17503_9_gram1121_run16 := by decide +kernel

private def box17503_9_gram1121_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1121_run16.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a0))).map Grid.toRows)
private def box17503_9_gram1121_run24 : Option (Grid 11) := box17503_9_gram1121_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run24_eq : (box17503_9_gram1121_run16.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a0)) = box17503_9_gram1121_run24 := by decide +kernel

private def box17503_9_gram1121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1121_run24.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a0))).map Grid.toRows)
private def box17503_9_gram1121_run32 : Option (Grid 11) := box17503_9_gram1121_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run32_eq : (box17503_9_gram1121_run24.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a0)) = box17503_9_gram1121_run32 := by decide +kernel

private def box17503_9_gram1121_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1121_run32.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084))).map Grid.toRows)
private def box17503_9_gram1121_run40 : Option (Grid 11) := box17503_9_gram1121_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run40_eq : (box17503_9_gram1121_run32.bind (run row17503Orientation.signs 8 0xa92191802130321021a992763294938491849084)) = box17503_9_gram1121_run40 := by decide +kernel

private def box17503_9_gram1121_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1121_run40.bind (run row17503Orientation.signs 2 0xa9219180))).map Grid.toRows)
private def box17503_9_gram1121_run48 : Option (Grid 11) := box17503_9_gram1121_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1121_run48_eq : (box17503_9_gram1121_run40.bind (run row17503Orientation.signs 2 0xa9219180)) = box17503_9_gram1121_run48 := by decide +kernel

private theorem box17503_9_gram1121_run : box17503_9_gram1120_left.bind (run row17503Orientation.signs 50 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a897a184a140a1a381a081a251a941a031) = box17503_9_gram1121_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a897a184a140a1a381a081a251a941a031 box17503_9_gram1121_run0_eq (run_from_eq row17503Orientation.signs 8 34 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a8 box17503_9_gram1121_run8_eq (run_from_eq row17503Orientation.signs 8 26 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a943 box17503_9_gram1121_run16_eq (run_from_eq row17503Orientation.signs 8 18 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a0 box17503_9_gram1121_run24_eq (run_from_eq row17503Orientation.signs 8 10 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a0 box17503_9_gram1121_run32_eq (run_from_eq row17503Orientation.signs 8 2 0xa92191802130321021a992763294938491849084 box17503_9_gram1121_run40_eq (box17503_9_gram1121_run48_eq))))))

def box17503_9_gram1121 : Tree 11 := .close 50 0xa92191802130321021a992763294938491849084a943905292a142a14381a251725121a084909276905292a1a2517251425121a09276a9439543a251725121a093a8a94375a154a14381a25121a053a851a850a897a184a140a1a381a081a251a941a031
private theorem box17503_9_gram1121_checked : box17503_9_gram1121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1120_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1121_run (by decide +kernel)

private def box17503_9_gram1122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1120_right.bind (run row17503Orientation.signs 8 0x97a193814381a25191a851a891a487a184a1a081a941a031))).map Grid.toRows)
private def box17503_9_gram1122_run0 : Option (Grid 11) := box17503_9_gram1122_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1122_run0_eq : (box17503_9_gram1120_right.bind (run row17503Orientation.signs 8 0x97a193814381a25191a851a891a487a184a1a081a941a031)) = box17503_9_gram1122_run0 := by decide +kernel

private def box17503_9_gram1122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1122_run0.bind (run row17503Orientation.signs 4 0x97a193814381a251))).map Grid.toRows)
private def box17503_9_gram1122_run8 : Option (Grid 11) := box17503_9_gram1122_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1122_run8_eq : (box17503_9_gram1122_run0.bind (run row17503Orientation.signs 4 0x97a193814381a251)) = box17503_9_gram1122_run8 := by decide +kernel

private theorem box17503_9_gram1122_run : box17503_9_gram1120_right.bind (run row17503Orientation.signs 12 0x97a193814381a25191a851a891a487a184a1a081a941a031) = box17503_9_gram1122_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x97a193814381a25191a851a891a487a184a1a081a941a031 box17503_9_gram1122_run0_eq (box17503_9_gram1122_run8_eq)

private def box17503_9_gram1122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1122_run8 0 0 8 10 (-91635955666055) false).map Grid.toRows)
private def box17503_9_gram1122_left : Option (Grid 11) := box17503_9_gram1122_leftRows.map Grid.ofRows
private theorem box17503_9_gram1122_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1122_run8 0 0 8 10 (-91635955666055) false = box17503_9_gram1122_left := by decide +kernel

private def box17503_9_gram1122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1122_run8 0 0 8 10 (-91635955666055) true).map Grid.toRows)
private def box17503_9_gram1122_right : Option (Grid 11) := box17503_9_gram1122_rightRows.map Grid.ofRows
private theorem box17503_9_gram1122_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1122_run8 0 0 8 10 (-91635955666055) true = box17503_9_gram1122_right := by decide +kernel

private def box17503_9_gram1123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1122_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a94121a053a891a851a8a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1123_run0 : Option (Grid 11) := box17503_9_gram1123_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1123_run0_eq : (box17503_9_gram1122_left.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a94121a053a891a851a8a381a081a25121a0)) = box17503_9_gram1123_run0 := by decide +kernel

private def box17503_9_gram1123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1123_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a941))).map Grid.toRows)
private def box17503_9_gram1123_run8 : Option (Grid 11) := box17503_9_gram1123_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1123_run8_eq : (box17503_9_gram1123_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a941)) = box17503_9_gram1123_run8 := by decide +kernel

private def box17503_9_gram1123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1123_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434351a251))).map Grid.toRows)
private def box17503_9_gram1123_run16 : Option (Grid 11) := box17503_9_gram1123_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1123_run16_eq : (box17503_9_gram1123_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a89276a9434351a251)) = box17503_9_gram1123_run16 := by decide +kernel

private theorem box17503_9_gram1123_run : box17503_9_gram1122_left.bind (run row17503Orientation.signs 24 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a94121a053a891a851a8a381a081a25121a0) = box17503_9_gram1123_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a94121a053a891a851a8a381a081a25121a0 box17503_9_gram1123_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a941 box17503_9_gram1123_run8_eq (box17503_9_gram1123_run16_eq))

def box17503_9_gram1123 : Tree 11 := .close 24 0x312032a921a993a89276a9434351a25172512130321093a875a154a13251a94121a053a891a851a8a381a081a25121a0
private theorem box17503_9_gram1123_checked : box17503_9_gram1123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1122_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1123_run (by decide +kernel)

private def box17503_9_gram1124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1122_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a851a887a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1124_run0 : Option (Grid 11) := box17503_9_gram1124_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1124_run0_eq : (box17503_9_gram1122_right.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a851a887a3a94384a1a381a081a25121a0)) = box17503_9_gram1124_run0 := by decide +kernel

private def box17503_9_gram1124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1124_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a8))).map Grid.toRows)
private def box17503_9_gram1124_run8 : Option (Grid 11) := box17503_9_gram1124_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1124_run8_eq : (box17503_9_gram1124_run0.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a8)) = box17503_9_gram1124_run8 := by decide +kernel

private def box17503_9_gram1124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1124_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a1))).map Grid.toRows)
private def box17503_9_gram1124_run16 : Option (Grid 11) := box17503_9_gram1124_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1124_run16_eq : (box17503_9_gram1124_run8.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a1)) = box17503_9_gram1124_run16 := by decide +kernel

private def box17503_9_gram1124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1124_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130))).map Grid.toRows)
private def box17503_9_gram1124_run24 : Option (Grid 11) := box17503_9_gram1124_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1124_run24_eq : (box17503_9_gram1124_run16.bind (run row17503Orientation.signs 8 0x21766194645391a265926372615292a1a25172512130)) = box17503_9_gram1124_run24 := by decide +kernel

private def box17503_9_gram1124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1124_run24.bind (run row17503Orientation.signs 3 0x217661946453))).map Grid.toRows)
private def box17503_9_gram1124_run32 : Option (Grid 11) := box17503_9_gram1124_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1124_run32_eq : (box17503_9_gram1124_run24.bind (run row17503Orientation.signs 3 0x217661946453)) = box17503_9_gram1124_run32 := by decide +kernel

private theorem box17503_9_gram1124_run : box17503_9_gram1122_right.bind (run row17503Orientation.signs 35 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a851a887a3a94384a1a381a081a25121a0) = box17503_9_gram1124_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a851a887a3a94384a1a381a081a25121a0 box17503_9_gram1124_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a8 box17503_9_gram1124_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a1 box17503_9_gram1124_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21766194645391a265926372615292a1a25172512130 box17503_9_gram1124_run24_eq (box17503_9_gram1124_run32_eq))))

def box17503_9_gram1124 : Tree 11 := .close 35 0x21766194645391a265926372615292a1a25172512130321032a8729682a58295a943954375a154a192a14381a25121a097a893a853a851a887a3a94384a1a381a081a25121a0
private theorem box17503_9_gram1124_checked : box17503_9_gram1124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1122_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1124_run (by decide +kernel)

def box17503_9_gram1122 : Tree 11 := .split 12 0x97a193814381a25191a851a891a487a184a1a081a941a031 8 10 (-91635955666055) box17503_9_gram1123 box17503_9_gram1124
private theorem box17503_9_gram1122_checked : box17503_9_gram1122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1120_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1122_run box17503_9_gram1122_left_eq box17503_9_gram1122_right_eq box17503_9_gram1123_checked box17503_9_gram1124_checked

def box17503_9_gram1120 : Tree 11 := .split 5 0x903151a8a38193818031 1 10 (116784291883524) box17503_9_gram1121 box17503_9_gram1122
private theorem box17503_9_gram1120_checked : box17503_9_gram1120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1119_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1120_run box17503_9_gram1120_left_eq box17503_9_gram1120_right_eq box17503_9_gram1121_checked box17503_9_gram1122_checked

private def box17503_9_gram1125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1119_right.bind (run row17503Orientation.signs 8 0x5198954354a19381438153a891a851a884a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram1125_run0 : Option (Grid 11) := box17503_9_gram1125_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1125_run0_eq : (box17503_9_gram1119_right.bind (run row17503Orientation.signs 8 0x5198954354a19381438153a891a851a884a1a381a08184318031)) = box17503_9_gram1125_run0 := by decide +kernel

private def box17503_9_gram1125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1125_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381))).map Grid.toRows)
private def box17503_9_gram1125_run8 : Option (Grid 11) := box17503_9_gram1125_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1125_run8_eq : (box17503_9_gram1125_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381)) = box17503_9_gram1125_run8 := by decide +kernel

private theorem box17503_9_gram1125_run : box17503_9_gram1119_right.bind (run row17503Orientation.signs 13 0x5198954354a19381438153a891a851a884a1a381a08184318031) = box17503_9_gram1125_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198954354a19381438153a891a851a884a1a381a08184318031 box17503_9_gram1125_run0_eq (box17503_9_gram1125_run8_eq)

private def box17503_9_gram1125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1125_run8 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1125_left : Option (Grid 11) := box17503_9_gram1125_leftRows.map Grid.ofRows
private theorem box17503_9_gram1125_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1125_run8 0 0 1 10 (116784291883524) false = box17503_9_gram1125_left := by decide +kernel

private def box17503_9_gram1125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1125_run8 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1125_right : Option (Grid 11) := box17503_9_gram1125_rightRows.map Grid.ofRows
private theorem box17503_9_gram1125_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1125_run8 0 0 1 10 (116784291883524) true = box17503_9_gram1125_right := by decide +kernel

private def box17503_9_gram1126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1125_left.bind (run row17503Orientation.signs 8 0x829592a1a251215050a8a041403154a195a851a85043a941))).map Grid.toRows)
private def box17503_9_gram1126_run0 : Option (Grid 11) := box17503_9_gram1126_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1126_run0_eq : (box17503_9_gram1125_left.bind (run row17503Orientation.signs 8 0x829592a1a251215050a8a041403154a195a851a85043a941)) = box17503_9_gram1126_run0 := by decide +kernel

private def box17503_9_gram1126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1126_run0.bind (run row17503Orientation.signs 4 0x829592a1a2512150))).map Grid.toRows)
private def box17503_9_gram1126_run8 : Option (Grid 11) := box17503_9_gram1126_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1126_run8_eq : (box17503_9_gram1126_run0.bind (run row17503Orientation.signs 4 0x829592a1a2512150)) = box17503_9_gram1126_run8 := by decide +kernel

private theorem box17503_9_gram1126_run : box17503_9_gram1125_left.bind (run row17503Orientation.signs 12 0x829592a1a251215050a8a041403154a195a851a85043a941) = box17503_9_gram1126_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x829592a1a251215050a8a041403154a195a851a85043a941 box17503_9_gram1126_run0_eq (box17503_9_gram1126_run8_eq)

private def box17503_9_gram1126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1126_run8 0 0 8 10 (-91635955666055) false).map Grid.toRows)
private def box17503_9_gram1126_left : Option (Grid 11) := box17503_9_gram1126_leftRows.map Grid.ofRows
private theorem box17503_9_gram1126_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1126_run8 0 0 8 10 (-91635955666055) false = box17503_9_gram1126_left := by decide +kernel

private def box17503_9_gram1126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1126_run8 0 0 8 10 (-91635955666055) true).map Grid.toRows)
private def box17503_9_gram1126_right : Option (Grid 11) := box17503_9_gram1126_rightRows.map Grid.ofRows
private theorem box17503_9_gram1126_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1126_run8 0 0 8 10 (-91635955666055) true = box17503_9_gram1126_right := by decide +kernel

private def box17503_9_gram1127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1126_left.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0a21095a853a891a851a840a1a381a081))).map Grid.toRows)
private def box17503_9_gram1127_run0 : Option (Grid 11) := box17503_9_gram1127_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1127_run0_eq : (box17503_9_gram1126_left.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0a21095a853a891a851a840a1a381a081)) = box17503_9_gram1127_run0 := by decide +kernel

private def box17503_9_gram1127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1127_run0.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0))).map Grid.toRows)
private def box17503_9_gram1127_run8 : Option (Grid 11) := box17503_9_gram1127_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1127_run8_eq : (box17503_9_gram1127_run0.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0)) = box17503_9_gram1127_run8 := by decide +kernel

private def box17503_9_gram1127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1127_run8.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295))).map Grid.toRows)
private def box17503_9_gram1127_run16 : Option (Grid 11) := box17503_9_gram1127_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1127_run16_eq : (box17503_9_gram1127_run8.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295)) = box17503_9_gram1127_run16 := by decide +kernel

private def box17503_9_gram1127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1127_run16.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a341))).map Grid.toRows)
private def box17503_9_gram1127_run24 : Option (Grid 11) := box17503_9_gram1127_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1127_run24_eq : (box17503_9_gram1127_run16.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a341)) = box17503_9_gram1127_run24 := by decide +kernel

private def box17503_9_gram1127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1127_run24.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295))).map Grid.toRows)
private def box17503_9_gram1127_run32 : Option (Grid 11) := box17503_9_gram1127_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1127_run32_eq : (box17503_9_gram1127_run24.bind (run row17503Orientation.signs 8 0x21766194645361527251652121306120321053a832a8659882a58295)) = box17503_9_gram1127_run32 := by decide +kernel

private def box17503_9_gram1127_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1127_run32.bind (run row17503Orientation.signs 6 0x217661946453615272516521))).map Grid.toRows)
private def box17503_9_gram1127_run40 : Option (Grid 11) := box17503_9_gram1127_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1127_run40_eq : (box17503_9_gram1127_run32.bind (run row17503Orientation.signs 6 0x217661946453615272516521)) = box17503_9_gram1127_run40 := by decide +kernel

private theorem box17503_9_gram1127_run : box17503_9_gram1126_left.bind (run row17503Orientation.signs 46 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0a21095a853a891a851a840a1a381a081) = box17503_9_gram1127_run40 :=
  run_from_eq row17503Orientation.signs 8 38 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0a21095a853a891a851a840a1a381a081 box17503_9_gram1127_run0_eq (run_from_eq row17503Orientation.signs 8 30 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0 box17503_9_gram1127_run8_eq (run_from_eq row17503Orientation.signs 8 22 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295 box17503_9_gram1127_run16_eq (run_from_eq row17503Orientation.signs 8 14 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a341 box17503_9_gram1127_run24_eq (run_from_eq row17503Orientation.signs 8 6 0x21766194645361527251652121306120321053a832a8659882a58295 box17503_9_gram1127_run32_eq (box17503_9_gram1127_run40_eq)))))

def box17503_9_gram1127 : Tree 11 := .close 46 0x21766194645361527251652121306120321053a832a8659882a58295a2856194605275a154a192a1a251a3412130321064a995a86598519882953295504354a192a193814351a251a94121a0a21095a853a891a851a840a1a381a081
private theorem box17503_9_gram1127_checked : box17503_9_gram1127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1126_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1127_run (by decide +kernel)

private def box17503_9_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1126_right.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a94121a095a891a851a8a985a285a381a081))).map Grid.toRows)
private def box17503_9_gram1128_run0 : Option (Grid 11) := box17503_9_gram1128_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1128_run0_eq : (box17503_9_gram1126_right.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a94121a095a891a851a8a985a285a381a081)) = box17503_9_gram1128_run0 := by decide +kernel

private def box17503_9_gram1128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1128_run0.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a941))).map Grid.toRows)
private def box17503_9_gram1128_run8 : Option (Grid 11) := box17503_9_gram1128_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1128_run8_eq : (box17503_9_gram1128_run0.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a941)) = box17503_9_gram1128_run8 := by decide +kernel

private def box17503_9_gram1128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1128_run8.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a8))).map Grid.toRows)
private def box17503_9_gram1128_run16 : Option (Grid 11) := box17503_9_gram1128_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1128_run16_eq : (box17503_9_gram1128_run8.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a8)) = box17503_9_gram1128_run16 := by decide +kernel

private def box17503_9_gram1128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1128_run16.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a1))).map Grid.toRows)
private def box17503_9_gram1128_run24 : Option (Grid 11) := box17503_9_gram1128_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1128_run24_eq : (box17503_9_gram1128_run16.bind (run row17503Orientation.signs 8 0x429392a142a1a271a2512130321093a832a87296927682a5829597a1)) = box17503_9_gram1128_run24 := by decide +kernel

private def box17503_9_gram1128_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1128_run24.bind (run row17503Orientation.signs 6 0x429392a142a1a271a2512130))).map Grid.toRows)
private def box17503_9_gram1128_run32 : Option (Grid 11) := box17503_9_gram1128_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1128_run32_eq : (box17503_9_gram1128_run24.bind (run row17503Orientation.signs 6 0x429392a142a1a271a2512130)) = box17503_9_gram1128_run32 := by decide +kernel

private theorem box17503_9_gram1128_run : box17503_9_gram1126_right.bind (run row17503Orientation.signs 38 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a94121a095a891a851a8a985a285a381a081) = box17503_9_gram1128_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a94121a095a891a851a8a985a285a381a081 box17503_9_gram1128_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a941 box17503_9_gram1128_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a8 box17503_9_gram1128_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x429392a142a1a271a2512130321093a832a87296927682a5829597a1 box17503_9_gram1128_run24_eq (box17503_9_gram1128_run32_eq))))

def box17503_9_gram1128 : Tree 11 := .close 38 0x429392a142a1a271a2512130321093a832a87296927682a5829597a192a14351a251725142512130321095a832a882a5829591a475a192a1a251a94121a095a891a851a8a985a285a381a081
private theorem box17503_9_gram1128_checked : box17503_9_gram1128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1126_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1128_run (by decide +kernel)

def box17503_9_gram1126 : Tree 11 := .split 12 0x829592a1a251215050a8a041403154a195a851a85043a941 8 10 (-91635955666055) box17503_9_gram1127 box17503_9_gram1128
private theorem box17503_9_gram1126_checked : box17503_9_gram1126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1125_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1126_run box17503_9_gram1126_left_eq box17503_9_gram1126_right_eq box17503_9_gram1127_checked box17503_9_gram1128_checked

private def box17503_9_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1125_right.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1129_run0 : Option (Grid 11) := box17503_9_gram1129_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run0_eq : (box17503_9_gram1125_right.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081)) = box17503_9_gram1129_run0 := by decide +kernel

private def box17503_9_gram1129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a8))).map Grid.toRows)
private def box17503_9_gram1129_run8 : Option (Grid 11) := box17503_9_gram1129_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run8_eq : (box17503_9_gram1129_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a8)) = box17503_9_gram1129_run8 := by decide +kernel

private def box17503_9_gram1129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a1))).map Grid.toRows)
private def box17503_9_gram1129_run16 : Option (Grid 11) := box17503_9_gram1129_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run16_eq : (box17503_9_gram1129_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a1)) = box17503_9_gram1129_run16 := by decide +kernel

private def box17503_9_gram1129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a251215061945043))).map Grid.toRows)
private def box17503_9_gram1129_run24 : Option (Grid 11) := box17503_9_gram1129_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run24_eq : (box17503_9_gram1129_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a251215061945043)) = box17503_9_gram1129_run24 := by decide +kernel

private def box17503_9_gram1129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295))).map Grid.toRows)
private def box17503_9_gram1129_run32 : Option (Grid 11) := box17503_9_gram1129_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run32_eq : (box17503_9_gram1129_run24.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295)) = box17503_9_gram1129_run32 := by decide +kernel

private def box17503_9_gram1129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run32.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a1))).map Grid.toRows)
private def box17503_9_gram1129_run40 : Option (Grid 11) := box17503_9_gram1129_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run40_eq : (box17503_9_gram1129_run32.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a1)) = box17503_9_gram1129_run40 := by decide +kernel

private def box17503_9_gram1129_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run40.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120))).map Grid.toRows)
private def box17503_9_gram1129_run48 : Option (Grid 11) := box17503_9_gram1129_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run48_eq : (box17503_9_gram1129_run40.bind (run row17503Orientation.signs 8 0x312032a8217682a56194a2517251648021306120)) = box17503_9_gram1129_run48 := by decide +kernel

private def box17503_9_gram1129_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1129_run48.bind (run row17503Orientation.signs 2 0x312032a8))).map Grid.toRows)
private def box17503_9_gram1129_run56 : Option (Grid 11) := box17503_9_gram1129_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1129_run56_eq : (box17503_9_gram1129_run48.bind (run row17503Orientation.signs 2 0x312032a8)) = box17503_9_gram1129_run56 := by decide +kernel

private theorem box17503_9_gram1129_run : box17503_9_gram1125_right.bind (run row17503Orientation.signs 58 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081) = box17503_9_gram1129_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081 box17503_9_gram1129_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a8 box17503_9_gram1129_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a1 box17503_9_gram1129_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a251215061945043 box17503_9_gram1129_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295 box17503_9_gram1129_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a1 box17503_9_gram1129_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a8217682a56194a2517251648021306120 box17503_9_gram1129_run48_eq (box17503_9_gram1129_run56_eq)))))))

def box17503_9_gram1129 : Tree 11 := .close 58 0x312032a8217682a56194a2517251648021306120321032a882a58295a2858694605292a16571a251648021306120321082953295605292a186716571a25121506194504375a154a14351403164a995a8519854a193814351a941a21053a891a861a851a891a451a487a184a154a140a1a381a081
private theorem box17503_9_gram1129_checked : box17503_9_gram1129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1125_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1129_run (by decide +kernel)

def box17503_9_gram1125 : Tree 11 := .split 13 0x5198954354a19381438153a891a851a884a1a381a08184318031 1 10 (116784291883524) box17503_9_gram1126 box17503_9_gram1129
private theorem box17503_9_gram1125_checked : box17503_9_gram1125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1119_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1125_run box17503_9_gram1125_left_eq box17503_9_gram1125_right_eq box17503_9_gram1126_checked box17503_9_gram1129_checked

def box17503_9_gram1119 : Tree 11 := .split 1 0x91a8 1 8 (186321595754437) box17503_9_gram1120 box17503_9_gram1125
private theorem box17503_9_gram1119_checked : box17503_9_gram1119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1118_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1119_run box17503_9_gram1119_left_eq box17503_9_gram1119_right_eq box17503_9_gram1120_checked box17503_9_gram1125_checked

private def box17503_9_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1118_right.bind (run row17503Orientation.signs 2 0xa94191a8))).map Grid.toRows)
private def box17503_9_gram1130_run0 : Option (Grid 11) := box17503_9_gram1130_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1130_run0_eq : (box17503_9_gram1118_right.bind (run row17503Orientation.signs 2 0xa94191a8)) = box17503_9_gram1130_run0 := by decide +kernel

private theorem box17503_9_gram1130_run : box17503_9_gram1118_right.bind (run row17503Orientation.signs 2 0xa94191a8) = box17503_9_gram1130_run0 :=
  box17503_9_gram1130_run0_eq

private def box17503_9_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1130_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1130_left : Option (Grid 11) := box17503_9_gram1130_leftRows.map Grid.ofRows
private theorem box17503_9_gram1130_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1130_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1130_left := by decide +kernel

private def box17503_9_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1130_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1130_right : Option (Grid 11) := box17503_9_gram1130_rightRows.map Grid.ofRows
private theorem box17503_9_gram1130_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1130_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1130_right := by decide +kernel

private def box17503_9_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1130_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081a251903151a8a08384a1a38193818031))).map Grid.toRows)
private def box17503_9_gram1131_run0 : Option (Grid 11) := box17503_9_gram1131_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1131_run0_eq : (box17503_9_gram1130_left.bind (run row17503Orientation.signs 8 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081a251903151a8a08384a1a38193818031)) = box17503_9_gram1131_run0 := by decide +kernel

private def box17503_9_gram1131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1131_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081))).map Grid.toRows)
private def box17503_9_gram1131_run8 : Option (Grid 11) := box17503_9_gram1131_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1131_run8_eq : (box17503_9_gram1131_run0.bind (run row17503Orientation.signs 8 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081)) = box17503_9_gram1131_run8 := by decide +kernel

private def box17503_9_gram1131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1131_run8.bind (run row17503Orientation.signs 6 0x93a8a94393a8a285a94382a0))).map Grid.toRows)
private def box17503_9_gram1131_run16 : Option (Grid 11) := box17503_9_gram1131_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1131_run16_eq : (box17503_9_gram1131_run8.bind (run row17503Orientation.signs 6 0x93a8a94393a8a285a94382a0)) = box17503_9_gram1131_run16 := by decide +kernel

private theorem box17503_9_gram1131_run : box17503_9_gram1130_left.bind (run row17503Orientation.signs 22 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081a251903151a8a08384a1a38193818031) = box17503_9_gram1131_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081a251903151a8a08384a1a38193818031 box17503_9_gram1131_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081 box17503_9_gram1131_run8_eq (box17503_9_gram1131_run16_eq))

private def box17503_9_gram1131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1131_run16 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1131_left : Option (Grid 11) := box17503_9_gram1131_leftRows.map Grid.ofRows
private theorem box17503_9_gram1131_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1131_run16 0 0 1 10 (116784291883524) false = box17503_9_gram1131_left := by decide +kernel

private def box17503_9_gram1131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1131_run16 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1131_right : Option (Grid 11) := box17503_9_gram1131_rightRows.map Grid.ofRows
private theorem box17503_9_gram1131_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1131_run16 0 0 1 10 (116784291883524) true = box17503_9_gram1131_right := by decide +kernel

private def box17503_9_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1131_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a872969184a94397a175a184a192a1a381a081))).map Grid.toRows)
private def box17503_9_gram1132_run0 : Option (Grid 11) := box17503_9_gram1132_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1132_run0_eq : (box17503_9_gram1131_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a872969184a94397a175a184a192a1a381a081)) = box17503_9_gram1132_run0 := by decide +kernel

private def box17503_9_gram1132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1132_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a87296))).map Grid.toRows)
private def box17503_9_gram1132_run8 : Option (Grid 11) := box17503_9_gram1132_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1132_run8_eq : (box17503_9_gram1132_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a87296)) = box17503_9_gram1132_run8 := by decide +kernel

private def box17503_9_gram1132_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1132_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381))).map Grid.toRows)
private def box17503_9_gram1132_run16 : Option (Grid 11) := box17503_9_gram1132_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1132_run16_eq : (box17503_9_gram1132_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a28592859543976297a154a192a14381)) = box17503_9_gram1132_run16 := by decide +kernel

private def box17503_9_gram1132_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1132_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276))).map Grid.toRows)
private def box17503_9_gram1132_run24 : Option (Grid 11) := box17503_9_gram1132_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1132_run24_eq : (box17503_9_gram1132_run16.bind (run row17503Orientation.signs 4 0x21a7219772969276)) = box17503_9_gram1132_run24 := by decide +kernel

private theorem box17503_9_gram1132_run : box17503_9_gram1131_left.bind (run row17503Orientation.signs 28 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a872969184a94397a175a184a192a1a381a081) = box17503_9_gram1132_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a872969184a94397a175a184a192a1a381a081 box17503_9_gram1132_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a87296 box17503_9_gram1132_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x21a7219772969276a28592859543976297a154a192a14381 box17503_9_gram1132_run16_eq (box17503_9_gram1132_run24_eq)))

def box17503_9_gram1132 : Tree 11 := .close 28 0x21a7219772969276a28592859543976297a154a192a14381a251725182a021a093a853a851a872969184a94397a175a184a192a1a381a081
private theorem box17503_9_gram1132_checked : box17503_9_gram1132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1131_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1132_run (by decide +kernel)

private def box17503_9_gram1133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1131_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a8918487a3a94375a184a154a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1133_run0 : Option (Grid 11) := box17503_9_gram1133_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run0_eq : (box17503_9_gram1131_right.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a8918487a3a94375a184a154a140a1a381a081)) = box17503_9_gram1133_run0 := by decide +kernel

private def box17503_9_gram1133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1133_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a89184))).map Grid.toRows)
private def box17503_9_gram1133_run8 : Option (Grid 11) := box17503_9_gram1133_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run8_eq : (box17503_9_gram1133_run0.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a89184)) = box17503_9_gram1133_run8 := by decide +kernel

private def box17503_9_gram1133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1133_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a251))).map Grid.toRows)
private def box17503_9_gram1133_run16 : Option (Grid 11) := box17503_9_gram1133_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run16_eq : (box17503_9_gram1133_run8.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a251)) = box17503_9_gram1133_run16 := by decide +kernel

private def box17503_9_gram1133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1133_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276))).map Grid.toRows)
private def box17503_9_gram1133_run24 : Option (Grid 11) := box17503_9_gram1133_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run24_eq : (box17503_9_gram1133_run16.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276)) = box17503_9_gram1133_run24 := by decide +kernel

private def box17503_9_gram1133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1133_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a94390439052))).map Grid.toRows)
private def box17503_9_gram1133_run32 : Option (Grid 11) := box17503_9_gram1133_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run32_eq : (box17503_9_gram1133_run24.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a94390439052)) = box17503_9_gram1133_run32 := by decide +kernel

private def box17503_9_gram1133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1133_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a9))).map Grid.toRows)
private def box17503_9_gram1133_run40 : Option (Grid 11) := box17503_9_gram1133_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run40_eq : (box17503_9_gram1133_run32.bind (run row17503Orientation.signs 8 0x943292a142a1a2914381a251a241849091302130321032a9)) = box17503_9_gram1133_run40 := by decide +kernel

private def box17503_9_gram1133_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1133_run40.bind (run row17503Orientation.signs 4 0x943292a142a1a291))).map Grid.toRows)
private def box17503_9_gram1133_run48 : Option (Grid 11) := box17503_9_gram1133_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1133_run48_eq : (box17503_9_gram1133_run40.bind (run row17503Orientation.signs 4 0x943292a142a1a291)) = box17503_9_gram1133_run48 := by decide +kernel

private theorem box17503_9_gram1133_run : box17503_9_gram1131_right.bind (run row17503Orientation.signs 52 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a8918487a3a94375a184a154a140a1a381a081) = box17503_9_gram1133_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a8918487a3a94375a184a154a140a1a381a081 box17503_9_gram1133_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a89184 box17503_9_gram1133_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a251 box17503_9_gram1133_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276 box17503_9_gram1133_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a94390439052 box17503_9_gram1133_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x943292a142a1a2914381a251a241849091302130321032a9 box17503_9_gram1133_run40_eq (box17503_9_gram1133_run48_eq))))))

def box17503_9_gram1133 : Tree 11 := .close 52 0x943292a142a1a2914381a251a241849091302130321032a921a993a8429892768295a9439043905292a1a251725121a097a895a893a89276a943954397a187a175a154a14381a2517251425182a021a093a851a850a8918487a3a94375a184a154a140a1a381a081
private theorem box17503_9_gram1133_checked : box17503_9_gram1133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1131_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1133_run (by decide +kernel)

def box17503_9_gram1131 : Tree 11 := .split 22 0x93a8a94393a8a285a94382a0a25121a093a8a285a94382a04381a081a251903151a8a08384a1a38193818031 1 10 (116784291883524) box17503_9_gram1132 box17503_9_gram1133
private theorem box17503_9_gram1131_checked : box17503_9_gram1131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1130_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1131_run box17503_9_gram1131_left_eq box17503_9_gram1131_right_eq box17503_9_gram1132_checked box17503_9_gram1133_checked

private def box17503_9_gram1134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1130_right.bind (run row17503Orientation.signs 8 0x40319543504354a19381438153a891a851a884a140a1a3818031))).map Grid.toRows)
private def box17503_9_gram1134_run0 : Option (Grid 11) := box17503_9_gram1134_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1134_run0_eq : (box17503_9_gram1130_right.bind (run row17503Orientation.signs 8 0x40319543504354a19381438153a891a851a884a140a1a3818031)) = box17503_9_gram1134_run0 := by decide +kernel

private def box17503_9_gram1134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1134_run0.bind (run row17503Orientation.signs 5 0x40319543504354a19381))).map Grid.toRows)
private def box17503_9_gram1134_run8 : Option (Grid 11) := box17503_9_gram1134_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1134_run8_eq : (box17503_9_gram1134_run0.bind (run row17503Orientation.signs 5 0x40319543504354a19381)) = box17503_9_gram1134_run8 := by decide +kernel

private theorem box17503_9_gram1134_run : box17503_9_gram1130_right.bind (run row17503Orientation.signs 13 0x40319543504354a19381438153a891a851a884a140a1a3818031) = box17503_9_gram1134_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x40319543504354a19381438153a891a851a884a140a1a3818031 box17503_9_gram1134_run0_eq (box17503_9_gram1134_run8_eq)

private def box17503_9_gram1134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1134_run8 0 0 1 10 (116784291883524) false).map Grid.toRows)
private def box17503_9_gram1134_left : Option (Grid 11) := box17503_9_gram1134_leftRows.map Grid.ofRows
private theorem box17503_9_gram1134_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1134_run8 0 0 1 10 (116784291883524) false = box17503_9_gram1134_left := by decide +kernel

private def box17503_9_gram1134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1134_run8 0 0 1 10 (116784291883524) true).map Grid.toRows)
private def box17503_9_gram1134_right : Option (Grid 11) := box17503_9_gram1134_rightRows.map Grid.ofRows
private theorem box17503_9_gram1134_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1134_run8 0 0 1 10 (116784291883524) true = box17503_9_gram1134_right := by decide +kernel

private def box17503_9_gram1135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1134_left.bind (run row17503Orientation.signs 8 0x75a14381a25121a093a851a887a184a1a381a081a251a941a041))).map Grid.toRows)
private def box17503_9_gram1135_run0 : Option (Grid 11) := box17503_9_gram1135_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1135_run0_eq : (box17503_9_gram1134_left.bind (run row17503Orientation.signs 8 0x75a14381a25121a093a851a887a184a1a381a081a251a941a041)) = box17503_9_gram1135_run0 := by decide +kernel

private def box17503_9_gram1135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1135_run0.bind (run row17503Orientation.signs 5 0x75a14381a25121a093a8))).map Grid.toRows)
private def box17503_9_gram1135_run8 : Option (Grid 11) := box17503_9_gram1135_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1135_run8_eq : (box17503_9_gram1135_run0.bind (run row17503Orientation.signs 5 0x75a14381a25121a093a8)) = box17503_9_gram1135_run8 := by decide +kernel

private theorem box17503_9_gram1135_run : box17503_9_gram1134_left.bind (run row17503Orientation.signs 13 0x75a14381a25121a093a851a887a184a1a381a081a251a941a041) = box17503_9_gram1135_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x75a14381a25121a093a851a887a184a1a381a081a251a941a041 box17503_9_gram1135_run0_eq (box17503_9_gram1135_run8_eq)

private def box17503_9_gram1135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1135_run8 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1135_left : Option (Grid 11) := box17503_9_gram1135_leftRows.map Grid.ofRows
private theorem box17503_9_gram1135_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1135_run8 0 0 8 10 (-79061787557319) false = box17503_9_gram1135_left := by decide +kernel

private def box17503_9_gram1135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1135_run8 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1135_right : Option (Grid 11) := box17503_9_gram1135_rightRows.map Grid.ofRows
private theorem box17503_9_gram1135_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1135_run8 0 0 8 10 (-79061787557319) true = box17503_9_gram1135_right := by decide +kernel

private def box17503_9_gram1136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1135_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a053a891a851a8a985a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1136_run0 : Option (Grid 11) := box17503_9_gram1136_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1136_run0_eq : (box17503_9_gram1135_left.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a053a891a851a8a985a381a081a25121a0)) = box17503_9_gram1136_run0 := by decide +kernel

private def box17503_9_gram1136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1136_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a0))).map Grid.toRows)
private def box17503_9_gram1136_run8 : Option (Grid 11) := box17503_9_gram1136_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1136_run8_eq : (box17503_9_gram1136_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a0)) = box17503_9_gram1136_run8 := by decide +kernel

private def box17503_9_gram1136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1136_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a1))).map Grid.toRows)
private def box17503_9_gram1136_run16 : Option (Grid 11) := box17503_9_gram1136_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1136_run16_eq : (box17503_9_gram1136_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a1)) = box17503_9_gram1136_run16 := by decide +kernel

private def box17503_9_gram1136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1136_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a2517251))).map Grid.toRows)
private def box17503_9_gram1136_run24 : Option (Grid 11) := box17503_9_gram1136_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1136_run24_eq : (box17503_9_gram1136_run16.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a2517251)) = box17503_9_gram1136_run24 := by decide +kernel

private def box17503_9_gram1136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1136_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a5))).map Grid.toRows)
private def box17503_9_gram1136_run32 : Option (Grid 11) := box17503_9_gram1136_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1136_run32_eq : (box17503_9_gram1136_run24.bind (run row17503Orientation.signs 8 0x321032a921a993a8a298a397927682a5)) = box17503_9_gram1136_run32 := by decide +kernel

private theorem box17503_9_gram1136_run : box17503_9_gram1135_left.bind (run row17503Orientation.signs 40 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a053a891a851a8a985a381a081a25121a0) = box17503_9_gram1136_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a053a891a851a8a985a381a081a25121a0 box17503_9_gram1136_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a0 box17503_9_gram1136_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a1 box17503_9_gram1136_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a2517251 box17503_9_gram1136_run24_eq (box17503_9_gram1136_run32_eq))))

def box17503_9_gram1136 : Tree 11 := .close 40 0x321032a921a993a8a298a397927682a58295a943976297a192a14351a25172512130321095a893a87296927691a497a175a154a192a1a25172513251a94121a053a891a851a8a985a381a081a25121a0
private theorem box17503_9_gram1136_checked : box17503_9_gram1136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1135_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1136_run (by decide +kernel)

private def box17503_9_gram1137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1135_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8918487a3a94384a1a381a081a25121a0))).map Grid.toRows)
private def box17503_9_gram1137_run0 : Option (Grid 11) := box17503_9_gram1137_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1137_run0_eq : (box17503_9_gram1135_right.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8918487a3a94384a1a381a081a25121a0)) = box17503_9_gram1137_run0 := by decide +kernel

private def box17503_9_gram1137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1137_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8))).map Grid.toRows)
private def box17503_9_gram1137_run8 : Option (Grid 11) := box17503_9_gram1137_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1137_run8_eq : (box17503_9_gram1137_run0.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8)) = box17503_9_gram1137_run8 := by decide +kernel

private def box17503_9_gram1137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1137_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a58295a94392a1))).map Grid.toRows)
private def box17503_9_gram1137_run16 : Option (Grid 11) := box17503_9_gram1137_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1137_run16_eq : (box17503_9_gram1137_run8.bind (run row17503Orientation.signs 8 0x312032a921a993a8a298927682a58295a94392a1)) = box17503_9_gram1137_run16 := by decide +kernel

private def box17503_9_gram1137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1137_run16.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_9_gram1137_run24 : Option (Grid 11) := box17503_9_gram1137_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1137_run24_eq : (box17503_9_gram1137_run16.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_9_gram1137_run24 := by decide +kernel

private theorem box17503_9_gram1137_run : box17503_9_gram1135_right.bind (run row17503Orientation.signs 26 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8918487a3a94384a1a381a081a25121a0) = box17503_9_gram1137_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8918487a3a94384a1a381a081a25121a0 box17503_9_gram1137_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8 box17503_9_gram1137_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x312032a921a993a8a298927682a58295a94392a1 box17503_9_gram1137_run16_eq (box17503_9_gram1137_run24_eq)))

def box17503_9_gram1137 : Tree 11 := .close 26 0x312032a921a993a8a298927682a58295a94392a14381a251725121a097a895a893a851a8918487a3a94384a1a381a081a25121a0
private theorem box17503_9_gram1137_checked : box17503_9_gram1137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1135_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1137_run (by decide +kernel)

def box17503_9_gram1135 : Tree 11 := .split 13 0x75a14381a25121a093a851a887a184a1a381a081a251a941a041 8 10 (-79061787557319) box17503_9_gram1136 box17503_9_gram1137
private theorem box17503_9_gram1135_checked : box17503_9_gram1135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1134_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1135_run box17503_9_gram1135_left_eq box17503_9_gram1135_right_eq box17503_9_gram1136_checked box17503_9_gram1137_checked

private def box17503_9_gram1138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1134_right.bind (run row17503Orientation.signs 8 0x93a854a14381a251a941a031215091a851a850a891a484a1a381a081a031))).map Grid.toRows)
private def box17503_9_gram1138_run0 : Option (Grid 11) := box17503_9_gram1138_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1138_run0_eq : (box17503_9_gram1134_right.bind (run row17503Orientation.signs 8 0x93a854a14381a251a941a031215091a851a850a891a484a1a381a081a031)) = box17503_9_gram1138_run0 := by decide +kernel

private def box17503_9_gram1138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1138_run0.bind (run row17503Orientation.signs 7 0x93a854a14381a251a941a0312150))).map Grid.toRows)
private def box17503_9_gram1138_run8 : Option (Grid 11) := box17503_9_gram1138_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1138_run8_eq : (box17503_9_gram1138_run0.bind (run row17503Orientation.signs 7 0x93a854a14381a251a941a0312150)) = box17503_9_gram1138_run8 := by decide +kernel

private theorem box17503_9_gram1138_run : box17503_9_gram1134_right.bind (run row17503Orientation.signs 15 0x93a854a14381a251a941a031215091a851a850a891a484a1a381a081a031) = box17503_9_gram1138_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a854a14381a251a941a031215091a851a850a891a484a1a381a081a031 box17503_9_gram1138_run0_eq (box17503_9_gram1138_run8_eq)

private def box17503_9_gram1138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1138_run8 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1138_left : Option (Grid 11) := box17503_9_gram1138_leftRows.map Grid.ofRows
private theorem box17503_9_gram1138_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1138_run8 0 0 8 10 (-79061787557319) false = box17503_9_gram1138_left := by decide +kernel

private def box17503_9_gram1138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1138_run8 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1138_right : Option (Grid 11) := box17503_9_gram1138_rightRows.map Grid.ofRows
private theorem box17503_9_gram1138_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1138_run8 0 0 8 10 (-79061787557319) true = box17503_9_gram1138_right := by decide +kernel

private def box17503_9_gram1139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1138_left.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a853a891a851a850a8a985a943a381a081))).map Grid.toRows)
private def box17503_9_gram1139_run0 : Option (Grid 11) := box17503_9_gram1139_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run0_eq : (box17503_9_gram1138_left.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a853a891a851a850a8a985a943a381a081)) = box17503_9_gram1139_run0 := by decide +kernel

private def box17503_9_gram1139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run0.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a8))).map Grid.toRows)
private def box17503_9_gram1139_run8 : Option (Grid 11) := box17503_9_gram1139_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run8_eq : (box17503_9_gram1139_run0.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a8)) = box17503_9_gram1139_run8 := by decide +kernel

private def box17503_9_gram1139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run8.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a943))).map Grid.toRows)
private def box17503_9_gram1139_run16 : Option (Grid 11) := box17503_9_gram1139_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run16_eq : (box17503_9_gram1139_run8.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a943)) = box17503_9_gram1139_run16 := by decide +kernel

private def box17503_9_gram1139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run16.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251))).map Grid.toRows)
private def box17503_9_gram1139_run24 : Option (Grid 11) := box17503_9_gram1139_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run24_eq : (box17503_9_gram1139_run16.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251)) = box17503_9_gram1139_run24 := by decide +kernel

private def box17503_9_gram1139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run24.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8))).map Grid.toRows)
private def box17503_9_gram1139_run32 : Option (Grid 11) := box17503_9_gram1139_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run32_eq : (box17503_9_gram1139_run24.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8)) = box17503_9_gram1139_run32 := by decide +kernel

private def box17503_9_gram1139_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run32.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052))).map Grid.toRows)
private def box17503_9_gram1139_run40 : Option (Grid 11) := box17503_9_gram1139_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run40_eq : (box17503_9_gram1139_run32.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052)) = box17503_9_gram1139_run40 := by decide +kernel

private def box17503_9_gram1139_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run40.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120))).map Grid.toRows)
private def box17503_9_gram1139_run48 : Option (Grid 11) := box17503_9_gram1139_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run48_eq : (box17503_9_gram1139_run40.bind (run row17503Orientation.signs 8 0x65434392637292a142a1a2717261a2517251652121306120)) = box17503_9_gram1139_run48 := by decide +kernel

private def box17503_9_gram1139_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1139_run48.bind (run row17503Orientation.signs 4 0x65434392637292a1))).map Grid.toRows)
private def box17503_9_gram1139_run56 : Option (Grid 11) := box17503_9_gram1139_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1139_run56_eq : (box17503_9_gram1139_run48.bind (run row17503Orientation.signs 4 0x65434392637292a1)) = box17503_9_gram1139_run56 := by decide +kernel

private theorem box17503_9_gram1139_run : box17503_9_gram1138_left.bind (run row17503Orientation.signs 60 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a853a891a851a850a8a985a943a381a081) = box17503_9_gram1139_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a853a891a851a850a8a985a943a381a081 box17503_9_gram1139_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a8 box17503_9_gram1139_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a943 box17503_9_gram1139_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251 box17503_9_gram1139_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8 box17503_9_gram1139_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052 box17503_9_gram1139_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x65434392637292a142a1a2717261a2517251652121306120 box17503_9_gram1139_run48_eq (box17503_9_gram1139_run56_eq)))))))

def box17503_9_gram1139 : Tree 11 := .close 60 0x65434392637292a142a1a2717261a2517251652121306120321093a832a882a582956194a9436052a2512130321064a995a893a892a832a8659882a58295a285a94392434351a251425121a0321095a893a8829591a4a94375a154a192a14351a251215095a893a853a891a851a850a8a985a943a381a081
private theorem box17503_9_gram1139_checked : box17503_9_gram1139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1138_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1139_run (by decide +kernel)

private def box17503_9_gram1140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1138_right.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a095a893a853a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_9_gram1140_run0 : Option (Grid 11) := box17503_9_gram1140_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1140_run0_eq : (box17503_9_gram1138_right.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a095a893a853a851a850a884a1a381a081)) = box17503_9_gram1140_run0 := by decide +kernel

private def box17503_9_gram1140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1140_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a0))).map Grid.toRows)
private def box17503_9_gram1140_run8 : Option (Grid 11) := box17503_9_gram1140_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1140_run8_eq : (box17503_9_gram1140_run0.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a0)) = box17503_9_gram1140_run8 := by decide +kernel

private def box17503_9_gram1140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1140_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a8))).map Grid.toRows)
private def box17503_9_gram1140_run16 : Option (Grid 11) := box17503_9_gram1140_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1140_run16_eq : (box17503_9_gram1140_run8.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a8)) = box17503_9_gram1140_run16 := by decide +kernel

private def box17503_9_gram1140_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1140_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a1))).map Grid.toRows)
private def box17503_9_gram1140_run24 : Option (Grid 11) := box17503_9_gram1140_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1140_run24_eq : (box17503_9_gram1140_run16.bind (run row17503Orientation.signs 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a1)) = box17503_9_gram1140_run24 := by decide +kernel

private def box17503_9_gram1140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1140_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a1213042103210))).map Grid.toRows)
private def box17503_9_gram1140_run32 : Option (Grid 11) := box17503_9_gram1140_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1140_run32_eq : (box17503_9_gram1140_run24.bind (run row17503Orientation.signs 8 0x321032542154429392a1213042103210)) = box17503_9_gram1140_run32 := by decide +kernel

private theorem box17503_9_gram1140_run : box17503_9_gram1138_right.bind (run row17503Orientation.signs 40 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a095a893a853a851a850a884a1a381a081) = box17503_9_gram1140_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a095a893a853a851a850a884a1a381a081 box17503_9_gram1140_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a0 box17503_9_gram1140_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a8 box17503_9_gram1140_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x321032542154429392a121304210321093a832a840988295a285a943905292a1 box17503_9_gram1140_run24_eq (box17503_9_gram1140_run32_eq))))

def box17503_9_gram1140 : Tree 11 := .close 40 0x321032542154429392a121304210321093a832a840988295a285a943905292a14351a25150212130321095a893a832a882a58295a94354a192a14351a25121a095a893a853a851a850a884a1a381a081
private theorem box17503_9_gram1140_checked : box17503_9_gram1140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1138_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1140_run (by decide +kernel)

def box17503_9_gram1138 : Tree 11 := .split 15 0x93a854a14381a251a941a031215091a851a850a891a484a1a381a081a031 8 10 (-79061787557319) box17503_9_gram1139 box17503_9_gram1140
private theorem box17503_9_gram1138_checked : box17503_9_gram1138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1134_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1138_run box17503_9_gram1138_left_eq box17503_9_gram1138_right_eq box17503_9_gram1139_checked box17503_9_gram1140_checked

def box17503_9_gram1134 : Tree 11 := .split 13 0x40319543504354a19381438153a891a851a884a140a1a3818031 1 10 (116784291883524) box17503_9_gram1135 box17503_9_gram1138
private theorem box17503_9_gram1134_checked : box17503_9_gram1134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1130_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1134_run box17503_9_gram1134_left_eq box17503_9_gram1134_right_eq box17503_9_gram1135_checked box17503_9_gram1138_checked

def box17503_9_gram1130 : Tree 11 := .split 2 0xa94191a8 1 8 (186321595754437) box17503_9_gram1131 box17503_9_gram1134
private theorem box17503_9_gram1130_checked : box17503_9_gram1130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1118_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1130_run box17503_9_gram1130_left_eq box17503_9_gram1130_right_eq box17503_9_gram1131_checked box17503_9_gram1134_checked

def box17503_9_gram1118 : Tree 11 := .split 2 0x91a451a4 8 10 (-85348871611687) box17503_9_gram1119 box17503_9_gram1130
theorem box17503_9_gram1118_checked : box17503_9_gram1118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1100_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1118_run box17503_9_gram1118_left_eq box17503_9_gram1118_right_eq box17503_9_gram1119_checked box17503_9_gram1130_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
