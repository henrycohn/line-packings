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
private def box17503_9_gram1205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1179_right.bind (run row17503Orientation.signs 2 0x51a88431))).map Grid.toRows)
private def box17503_9_gram1205_run0 : Option (Grid 11) := box17503_9_gram1205_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1205_run0_eq : (box17503_9_gram1179_right.bind (run row17503Orientation.signs 2 0x51a88431)) = box17503_9_gram1205_run0 := by decide +kernel

private theorem box17503_9_gram1205_run : box17503_9_gram1179_right.bind (run row17503Orientation.signs 2 0x51a88431) = box17503_9_gram1205_run0 :=
  box17503_9_gram1205_run0_eq

private def box17503_9_gram1205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1205_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram1205_left : Option (Grid 11) := box17503_9_gram1205_leftRows.map Grid.ofRows
private theorem box17503_9_gram1205_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1205_run0 0 0 1 10 (135645544046627) false = box17503_9_gram1205_left := by decide +kernel

private def box17503_9_gram1205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1205_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram1205_right : Option (Grid 11) := box17503_9_gram1205_rightRows.map Grid.ofRows
private theorem box17503_9_gram1205_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1205_run0 0 0 1 10 (135645544046627) true = box17503_9_gram1205_right := by decide +kernel

private def box17503_9_gram1206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1205_left.bind (run row17503Orientation.signs 2 0x54a1a371))).map Grid.toRows)
private def box17503_9_gram1206_run0 : Option (Grid 11) := box17503_9_gram1206_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1206_run0_eq : (box17503_9_gram1205_left.bind (run row17503Orientation.signs 2 0x54a1a371)) = box17503_9_gram1206_run0 := by decide +kernel

private theorem box17503_9_gram1206_run : box17503_9_gram1205_left.bind (run row17503Orientation.signs 2 0x54a1a371) = box17503_9_gram1206_run0 :=
  box17503_9_gram1206_run0_eq

private def box17503_9_gram1206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1206_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1206_left : Option (Grid 11) := box17503_9_gram1206_leftRows.map Grid.ofRows
private theorem box17503_9_gram1206_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1206_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram1206_left := by decide +kernel

private def box17503_9_gram1206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1206_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1206_right : Option (Grid 11) := box17503_9_gram1206_rightRows.map Grid.ofRows
private theorem box17503_9_gram1206_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1206_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram1206_right := by decide +kernel

private def box17503_9_gram1207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1206_left.bind (run row17503Orientation.signs 8 0x95a8954390a1938143817451a9419031503175a853a891a851a884a1a081))).map Grid.toRows)
private def box17503_9_gram1207_run0 : Option (Grid 11) := box17503_9_gram1207_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1207_run0_eq : (box17503_9_gram1206_left.bind (run row17503Orientation.signs 8 0x95a8954390a1938143817451a9419031503175a853a891a851a884a1a081)) = box17503_9_gram1207_run0 := by decide +kernel

private def box17503_9_gram1207_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1207_run0.bind (run row17503Orientation.signs 7 0x95a8954390a1938143817451a941))).map Grid.toRows)
private def box17503_9_gram1207_run8 : Option (Grid 11) := box17503_9_gram1207_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1207_run8_eq : (box17503_9_gram1207_run0.bind (run row17503Orientation.signs 7 0x95a8954390a1938143817451a941)) = box17503_9_gram1207_run8 := by decide +kernel

private theorem box17503_9_gram1207_run : box17503_9_gram1206_left.bind (run row17503Orientation.signs 15 0x95a8954390a1938143817451a9419031503175a853a891a851a884a1a081) = box17503_9_gram1207_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x95a8954390a1938143817451a9419031503175a853a891a851a884a1a081 box17503_9_gram1207_run0_eq (box17503_9_gram1207_run8_eq)

private def box17503_9_gram1207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1207_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1207_left : Option (Grid 11) := box17503_9_gram1207_leftRows.map Grid.ofRows
private theorem box17503_9_gram1207_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1207_run8 0 0 1 8 (186321595754437) false = box17503_9_gram1207_left := by decide +kernel

private def box17503_9_gram1207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1207_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1207_right : Option (Grid 11) := box17503_9_gram1207_rightRows.map Grid.ofRows
private theorem box17503_9_gram1207_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1207_run8 0 0 1 8 (186321595754437) true = box17503_9_gram1207_right := by decide +kernel

private def box17503_9_gram1208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1207_left.bind (run row17503Orientation.signs 2 0x51988031))).map Grid.toRows)
private def box17503_9_gram1208_run0 : Option (Grid 11) := box17503_9_gram1208_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1208_run0_eq : (box17503_9_gram1207_left.bind (run row17503Orientation.signs 2 0x51988031)) = box17503_9_gram1208_run0 := by decide +kernel

private theorem box17503_9_gram1208_run : box17503_9_gram1207_left.bind (run row17503Orientation.signs 2 0x51988031) = box17503_9_gram1208_run0 :=
  box17503_9_gram1208_run0_eq

private def box17503_9_gram1208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1208_run0 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1208_left : Option (Grid 11) := box17503_9_gram1208_leftRows.map Grid.ofRows
private theorem box17503_9_gram1208_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1208_run0 0 0 1 10 (129358459992259) false = box17503_9_gram1208_left := by decide +kernel

private def box17503_9_gram1208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1208_run0 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1208_right : Option (Grid 11) := box17503_9_gram1208_rightRows.map Grid.ofRows
private theorem box17503_9_gram1208_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1208_run0 0 0 1 10 (129358459992259) true = box17503_9_gram1208_right := by decide +kernel

private def box17503_9_gram1209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1208_left.bind (run row17503Orientation.signs 8 0x829592a1a25121505043403154a1438195a853a851a884a140a1a381a941))).map Grid.toRows)
private def box17503_9_gram1209_run0 : Option (Grid 11) := box17503_9_gram1209_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1209_run0_eq : (box17503_9_gram1208_left.bind (run row17503Orientation.signs 8 0x829592a1a25121505043403154a1438195a853a851a884a140a1a381a941)) = box17503_9_gram1209_run0 := by decide +kernel

private def box17503_9_gram1209_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1209_run0.bind (run row17503Orientation.signs 7 0x829592a1a25121505043403154a1))).map Grid.toRows)
private def box17503_9_gram1209_run8 : Option (Grid 11) := box17503_9_gram1209_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1209_run8_eq : (box17503_9_gram1209_run0.bind (run row17503Orientation.signs 7 0x829592a1a25121505043403154a1)) = box17503_9_gram1209_run8 := by decide +kernel

private theorem box17503_9_gram1209_run : box17503_9_gram1208_left.bind (run row17503Orientation.signs 15 0x829592a1a25121505043403154a1438195a853a851a884a140a1a381a941) = box17503_9_gram1209_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x829592a1a25121505043403154a1438195a853a851a884a140a1a381a941 box17503_9_gram1209_run0_eq (box17503_9_gram1209_run8_eq)

private def box17503_9_gram1209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1209_run8 0 0 8 10 (-91635955666055) false).map Grid.toRows)
private def box17503_9_gram1209_left : Option (Grid 11) := box17503_9_gram1209_leftRows.map Grid.ofRows
private theorem box17503_9_gram1209_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1209_run8 0 0 8 10 (-91635955666055) false = box17503_9_gram1209_left := by decide +kernel

private def box17503_9_gram1209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1209_run8 0 0 8 10 (-91635955666055) true).map Grid.toRows)
private def box17503_9_gram1209_right : Option (Grid 11) := box17503_9_gram1209_rightRows.map Grid.ofRows
private theorem box17503_9_gram1209_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1209_run8 0 0 8 10 (-91635955666055) true = box17503_9_gram1209_right := by decide +kernel

private def box17503_9_gram1210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1209_left.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a850a886a7a285718387a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1210_run0 : Option (Grid 11) := box17503_9_gram1210_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run0_eq : (box17503_9_gram1209_left.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a850a886a7a285718387a140a1a381a081)) = box17503_9_gram1210_run0 := by decide +kernel

private def box17503_9_gram1210_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1210_run0.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a8))).map Grid.toRows)
private def box17503_9_gram1210_run8 : Option (Grid 11) := box17503_9_gram1210_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run8_eq : (box17503_9_gram1210_run0.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a8)) = box17503_9_gram1210_run8 := by decide +kernel

private def box17503_9_gram1210_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1210_run8.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a19381))).map Grid.toRows)
private def box17503_9_gram1210_run16 : Option (Grid 11) := box17503_9_gram1210_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run16_eq : (box17503_9_gram1210_run8.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a19381)) = box17503_9_gram1210_run16 := by decide +kernel

private def box17503_9_gram1210_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1210_run16.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8))).map Grid.toRows)
private def box17503_9_gram1210_run24 : Option (Grid 11) := box17503_9_gram1210_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run24_eq : (box17503_9_gram1210_run16.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8)) = box17503_9_gram1210_run24 := by decide +kernel

private def box17503_9_gram1210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1210_run24.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a5829561946052))).map Grid.toRows)
private def box17503_9_gram1210_run32 : Option (Grid 11) := box17503_9_gram1210_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run32_eq : (box17503_9_gram1210_run24.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a5829561946052)) = box17503_9_gram1210_run32 := by decide +kernel

private def box17503_9_gram1210_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1210_run32.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a2517251425165212130))).map Grid.toRows)
private def box17503_9_gram1210_run40 : Option (Grid 11) := box17503_9_gram1210_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run40_eq : (box17503_9_gram1210_run32.bind (run row17503Orientation.signs 8 0x64727462645242a16571a2717261a2517251425165212130)) = box17503_9_gram1210_run40 := by decide +kernel

private def box17503_9_gram1210_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1210_run40.bind (run row17503Orientation.signs 4 0x64727462645242a1))).map Grid.toRows)
private def box17503_9_gram1210_run48 : Option (Grid 11) := box17503_9_gram1210_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1210_run48_eq : (box17503_9_gram1210_run40.bind (run row17503Orientation.signs 4 0x64727462645242a1)) = box17503_9_gram1210_run48 := by decide +kernel

private theorem box17503_9_gram1210_run : box17503_9_gram1209_left.bind (run row17503Orientation.signs 52 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a850a886a7a285718387a140a1a381a081) = box17503_9_gram1210_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a850a886a7a285718387a140a1a381a081 box17503_9_gram1210_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a8 box17503_9_gram1210_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a19381 box17503_9_gram1210_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8 box17503_9_gram1210_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a5829561946052 box17503_9_gram1210_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x64727462645242a16571a2717261a2517251425165212130 box17503_9_gram1210_run40_eq (box17503_9_gram1210_run48_eq))))))

def box17503_9_gram1210 : Tree 11 := .close 52 0x64727462645242a16571a2717261a25172514251652121306120321032a8429682a582956194605275a154a192a1a2512130321064a995a8659851983295504374a154a192a193814351a251a941215095a853a891a851a850a886a7a285718387a140a1a381a081
private theorem box17503_9_gram1210_checked : box17503_9_gram1210.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1209_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1210_run (by decide +kernel)

private def box17503_9_gram1211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1209_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a94392a14351a25195a893a853a851a8a381))).map Grid.toRows)
private def box17503_9_gram1211_run0 : Option (Grid 11) := box17503_9_gram1211_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1211_run0_eq : (box17503_9_gram1209_right.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a94392a14351a25195a893a853a851a8a381)) = box17503_9_gram1211_run0 := by decide +kernel

private def box17503_9_gram1211_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1211_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a943))).map Grid.toRows)
private def box17503_9_gram1211_run8 : Option (Grid 11) := box17503_9_gram1211_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1211_run8_eq : (box17503_9_gram1211_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a943)) = box17503_9_gram1211_run8 := by decide +kernel

private def box17503_9_gram1211_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1211_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a251))).map Grid.toRows)
private def box17503_9_gram1211_run16 : Option (Grid 11) := box17503_9_gram1211_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1211_run16_eq : (box17503_9_gram1211_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a251)) = box17503_9_gram1211_run16 := by decide +kernel

private def box17503_9_gram1211_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1211_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8))).map Grid.toRows)
private def box17503_9_gram1211_run24 : Option (Grid 11) := box17503_9_gram1211_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1211_run24_eq : (box17503_9_gram1211_run16.bind (run row17503Orientation.signs 8 0xa291a2717261a251a941918021306120321032a8)) = box17503_9_gram1211_run24 := by decide +kernel

private def box17503_9_gram1211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1211_run24.bind (run row17503Orientation.signs 2 0xa291a271))).map Grid.toRows)
private def box17503_9_gram1211_run32 : Option (Grid 11) := box17503_9_gram1211_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1211_run32_eq : (box17503_9_gram1211_run24.bind (run row17503Orientation.signs 2 0xa291a271)) = box17503_9_gram1211_run32 := by decide +kernel

private theorem box17503_9_gram1211_run : box17503_9_gram1209_right.bind (run row17503Orientation.signs 34 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a94392a14351a25195a893a853a851a8a381) = box17503_9_gram1211_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a94392a14351a25195a893a853a851a8a381 box17503_9_gram1211_run0_eq (run_from_eq row17503Orientation.signs 8 18 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a943 box17503_9_gram1211_run8_eq (run_from_eq row17503Orientation.signs 8 10 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a251 box17503_9_gram1211_run16_eq (run_from_eq row17503Orientation.signs 8 2 0xa291a2717261a251a941918021306120321032a8 box17503_9_gram1211_run24_eq (box17503_9_gram1211_run32_eq))))

def box17503_9_gram1211 : Tree 11 := .close 34 0xa291a2717261a251a941918021306120321032a882a5829561949052605292a19081a2515021213064a995a832a865988295a94392a14351a25195a893a853a851a8a381
private theorem box17503_9_gram1211_checked : box17503_9_gram1211.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1209_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1211_run (by decide +kernel)

def box17503_9_gram1209 : Tree 11 := .split 15 0x829592a1a25121505043403154a1438195a853a851a884a140a1a381a941 8 10 (-91635955666055) box17503_9_gram1210 box17503_9_gram1211
private theorem box17503_9_gram1209_checked : box17503_9_gram1209.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1208_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1209_run box17503_9_gram1209_left_eq box17503_9_gram1209_right_eq box17503_9_gram1210_checked box17503_9_gram1211_checked

private def box17503_9_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1208_right.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a851a891a451a484a154a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1212_run0 : Option (Grid 11) := box17503_9_gram1212_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run0_eq : (box17503_9_gram1208_right.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a851a891a451a484a154a140a1a381a081)) = box17503_9_gram1212_run0 := by decide +kernel

private def box17503_9_gram1212_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run0.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a8))).map Grid.toRows)
private def box17503_9_gram1212_run8 : Option (Grid 11) := box17503_9_gram1212_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run8_eq : (box17503_9_gram1212_run0.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a8)) = box17503_9_gram1212_run8 := by decide +kernel

private def box17503_9_gram1212_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run8.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a85198))).map Grid.toRows)
private def box17503_9_gram1212_run16 : Option (Grid 11) := box17503_9_gram1212_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run16_eq : (box17503_9_gram1212_run8.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a85198)) = box17503_9_gram1212_run16 := by decide +kernel

private def box17503_9_gram1212_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run16.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295))).map Grid.toRows)
private def box17503_9_gram1212_run24 : Option (Grid 11) := box17503_9_gram1212_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run24_eq : (box17503_9_gram1212_run16.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295)) = box17503_9_gram1212_run24 := by decide +kernel

private def box17503_9_gram1212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run24.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a58295))).map Grid.toRows)
private def box17503_9_gram1212_run32 : Option (Grid 11) := box17503_9_gram1212_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run32_eq : (box17503_9_gram1212_run24.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a58295)) = box17503_9_gram1212_run32 := by decide +kernel

private def box17503_9_gram1212_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run32.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a25182314031652150219180))).map Grid.toRows)
private def box17503_9_gram1212_run40 : Option (Grid 11) := box17503_9_gram1212_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run40_eq : (box17503_9_gram1212_run32.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a27172616451a25182314031652150219180)) = box17503_9_gram1212_run40 := by decide +kernel

private def box17503_9_gram1212_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run40.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a271))).map Grid.toRows)
private def box17503_9_gram1212_run48 : Option (Grid 11) := box17503_9_gram1212_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run48_eq : (box17503_9_gram1212_run40.bind (run row17503Orientation.signs 8 0x80648692649260929052605292a142a19081a271)) = box17503_9_gram1212_run48 := by decide +kernel

private def box17503_9_gram1212_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1212_run48.bind (run row17503Orientation.signs 2 0x80648692))).map Grid.toRows)
private def box17503_9_gram1212_run56 : Option (Grid 11) := box17503_9_gram1212_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1212_run56_eq : (box17503_9_gram1212_run48.bind (run row17503Orientation.signs 2 0x80648692)) = box17503_9_gram1212_run56 := by decide +kernel

private theorem box17503_9_gram1212_run : box17503_9_gram1208_right.bind (run row17503Orientation.signs 58 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a851a891a451a484a154a140a1a381a081) = box17503_9_gram1212_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a851a891a451a484a154a140a1a381a081 box17503_9_gram1212_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a8 box17503_9_gram1212_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a85198 box17503_9_gram1212_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295 box17503_9_gram1212_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a58295 box17503_9_gram1212_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x80648692649260929052605292a142a19081a27172616451a25182314031652150219180 box17503_9_gram1212_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x80648692649260929052605292a142a19081a271 box17503_9_gram1212_run48_eq (box17503_9_gram1212_run56_eq)))))))

def box17503_9_gram1212 : Tree 11 := .close 58 0x80648692649260929052605292a142a19081a27172616451a2518231403165215021918021306120321032a85098429682a582959052605292a1a2512130321065983295619454a192a1a251215064a995a8519850439381908143514251a94153a891a851a891a451a484a154a140a1a381a081
private theorem box17503_9_gram1212_checked : box17503_9_gram1212.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1208_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1212_run (by decide +kernel)

def box17503_9_gram1208 : Tree 11 := .split 2 0x51988031 1 10 (129358459992259) box17503_9_gram1209 box17503_9_gram1212
private theorem box17503_9_gram1208_checked : box17503_9_gram1208.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1207_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1208_run box17503_9_gram1208_left_eq box17503_9_gram1208_right_eq box17503_9_gram1209_checked box17503_9_gram1212_checked

private def box17503_9_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1207_right.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a850a8a943a38193814381a08184318031))).map Grid.toRows)
private def box17503_9_gram1213_run0 : Option (Grid 11) := box17503_9_gram1213_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1213_run0_eq : (box17503_9_gram1207_right.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a850a8a943a38193814381a08184318031)) = box17503_9_gram1213_run0 := by decide +kernel

private def box17503_9_gram1213_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1213_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a8))).map Grid.toRows)
private def box17503_9_gram1213_run8 : Option (Grid 11) := box17503_9_gram1213_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1213_run8_eq : (box17503_9_gram1213_run0.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a8)) = box17503_9_gram1213_run8 := by decide +kernel

private def box17503_9_gram1213_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1213_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251))).map Grid.toRows)
private def box17503_9_gram1213_run16 : Option (Grid 11) := box17503_9_gram1213_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1213_run16_eq : (box17503_9_gram1213_run8.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251)) = box17503_9_gram1213_run16 := by decide +kernel

private def box17503_9_gram1213_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1213_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a1))).map Grid.toRows)
private def box17503_9_gram1213_run24 : Option (Grid 11) := box17503_9_gram1213_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1213_run24_eq : (box17503_9_gram1213_run16.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a1)) = box17503_9_gram1213_run24 := by decide +kernel

private def box17503_9_gram1213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1213_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a25172516521))).map Grid.toRows)
private def box17503_9_gram1213_run32 : Option (Grid 11) := box17503_9_gram1213_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1213_run32_eq : (box17503_9_gram1213_run24.bind (run row17503Orientation.signs 8 0x321032a8217682a56194645361524351a25172516521)) = box17503_9_gram1213_run32 := by decide +kernel

private def box17503_9_gram1213_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1213_run32.bind (run row17503Orientation.signs 3 0x321032a82176))).map Grid.toRows)
private def box17503_9_gram1213_run40 : Option (Grid 11) := box17503_9_gram1213_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1213_run40_eq : (box17503_9_gram1213_run32.bind (run row17503Orientation.signs 3 0x321032a82176)) = box17503_9_gram1213_run40 := by decide +kernel

private theorem box17503_9_gram1213_run : box17503_9_gram1207_right.bind (run row17503Orientation.signs 43 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a850a8a943a38193814381a08184318031) = box17503_9_gram1213_run40 :=
  run_from_eq row17503Orientation.signs 8 35 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a850a8a943a38193814381a08184318031 box17503_9_gram1213_run0_eq (run_from_eq row17503Orientation.signs 8 27 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a8 box17503_9_gram1213_run8_eq (run_from_eq row17503Orientation.signs 8 19 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251 box17503_9_gram1213_run16_eq (run_from_eq row17503Orientation.signs 8 11 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a1 box17503_9_gram1213_run24_eq (run_from_eq row17503Orientation.signs 8 3 0x321032a8217682a56194645361524351a25172516521 box17503_9_gram1213_run32_eq (box17503_9_gram1213_run40_eq)))))

def box17503_9_gram1213 : Tree 11 := .close 43 0x321032a8217682a56194645361524351a2517251652121303210659882953295619475a154a192a1213064a995a8329592a19381a251a9412150a21095a853a891a861a851a850a8a943a38193814381a08184318031
private theorem box17503_9_gram1213_checked : box17503_9_gram1213.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1207_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1213_run (by decide +kernel)

def box17503_9_gram1207 : Tree 11 := .split 15 0x95a8954390a1938143817451a9419031503175a853a891a851a884a1a081 1 8 (186321595754437) box17503_9_gram1208 box17503_9_gram1213
private theorem box17503_9_gram1207_checked : box17503_9_gram1207.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1206_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1207_run box17503_9_gram1207_left_eq box17503_9_gram1207_right_eq box17503_9_gram1208_checked box17503_9_gram1213_checked

private def box17503_9_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1206_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8))).map Grid.toRows)
private def box17503_9_gram1214_run0 : Option (Grid 11) := box17503_9_gram1214_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1214_run0_eq : (box17503_9_gram1206_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8)) = box17503_9_gram1214_run0 := by decide +kernel

private theorem box17503_9_gram1214_run : box17503_9_gram1206_right.bind (run row17503Orientation.signs 5 0x54a1a94153a891a851a8) = box17503_9_gram1214_run0 :=
  box17503_9_gram1214_run0_eq

private def box17503_9_gram1214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1214_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1214_left : Option (Grid 11) := box17503_9_gram1214_leftRows.map Grid.ofRows
private theorem box17503_9_gram1214_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1214_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1214_left := by decide +kernel

private def box17503_9_gram1214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1214_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1214_right : Option (Grid 11) := box17503_9_gram1214_rightRows.map Grid.ofRows
private theorem box17503_9_gram1214_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1214_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1214_right := by decide +kernel

private def box17503_9_gram1215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1214_left.bind (run row17503Orientation.signs 7 0x43819031954384a1938143818031))).map Grid.toRows)
private def box17503_9_gram1215_run0 : Option (Grid 11) := box17503_9_gram1215_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1215_run0_eq : (box17503_9_gram1214_left.bind (run row17503Orientation.signs 7 0x43819031954384a1938143818031)) = box17503_9_gram1215_run0 := by decide +kernel

private theorem box17503_9_gram1215_run : box17503_9_gram1214_left.bind (run row17503Orientation.signs 7 0x43819031954384a1938143818031) = box17503_9_gram1215_run0 :=
  box17503_9_gram1215_run0_eq

private def box17503_9_gram1215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1215_run0 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1215_left : Option (Grid 11) := box17503_9_gram1215_leftRows.map Grid.ofRows
private theorem box17503_9_gram1215_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1215_run0 0 0 8 10 (-79061787557319) false = box17503_9_gram1215_left := by decide +kernel

private def box17503_9_gram1215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1215_run0 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1215_right : Option (Grid 11) := box17503_9_gram1215_rightRows.map Grid.ofRows
private theorem box17503_9_gram1215_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1215_run0 0 0 8 10 (-79061787557319) true = box17503_9_gram1215_right := by decide +kernel

private def box17503_9_gram1216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1215_left.bind (run row17503Orientation.signs 8 0x93a88295a94392a195a893a8a943a251215093a8a9434381503193a853a891a851a8a94384a1a381))).map Grid.toRows)
private def box17503_9_gram1216_run0 : Option (Grid 11) := box17503_9_gram1216_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1216_run0_eq : (box17503_9_gram1215_left.bind (run row17503Orientation.signs 8 0x93a88295a94392a195a893a8a943a251215093a8a9434381503193a853a891a851a8a94384a1a381)) = box17503_9_gram1216_run0 := by decide +kernel

private def box17503_9_gram1216_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1216_run0.bind (run row17503Orientation.signs 8 0x93a88295a94392a195a893a8a943a251215093a8a9434381))).map Grid.toRows)
private def box17503_9_gram1216_run8 : Option (Grid 11) := box17503_9_gram1216_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1216_run8_eq : (box17503_9_gram1216_run0.bind (run row17503Orientation.signs 8 0x93a88295a94392a195a893a8a943a251215093a8a9434381)) = box17503_9_gram1216_run8 := by decide +kernel

private def box17503_9_gram1216_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1216_run8.bind (run row17503Orientation.signs 4 0x93a88295a94392a1))).map Grid.toRows)
private def box17503_9_gram1216_run16 : Option (Grid 11) := box17503_9_gram1216_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1216_run16_eq : (box17503_9_gram1216_run8.bind (run row17503Orientation.signs 4 0x93a88295a94392a1)) = box17503_9_gram1216_run16 := by decide +kernel

private theorem box17503_9_gram1216_run : box17503_9_gram1215_left.bind (run row17503Orientation.signs 20 0x93a88295a94392a195a893a8a943a251215093a8a9434381503193a853a891a851a8a94384a1a381) = box17503_9_gram1216_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x93a88295a94392a195a893a8a943a251215093a8a9434381503193a853a891a851a8a94384a1a381 box17503_9_gram1216_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x93a88295a94392a195a893a8a943a251215093a8a9434381 box17503_9_gram1216_run8_eq (box17503_9_gram1216_run16_eq))

private def box17503_9_gram1216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1216_run16 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1216_left : Option (Grid 11) := box17503_9_gram1216_leftRows.map Grid.ofRows
private theorem box17503_9_gram1216_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1216_run16 0 0 1 10 (129358459992259) false = box17503_9_gram1216_left := by decide +kernel

private def box17503_9_gram1216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1216_run16 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1216_right : Option (Grid 11) := box17503_9_gram1216_rightRows.map Grid.ofRows
private theorem box17503_9_gram1216_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1216_run16 0 0 1 10 (129358459992259) true = box17503_9_gram1216_right := by decide +kernel

private def box17503_9_gram1217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1216_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a14381a25121a051a887a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram1217_run0 : Option (Grid 11) := box17503_9_gram1217_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1217_run0_eq : (box17503_9_gram1216_left.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a14381a25121a051a887a384a1a381a081)) = box17503_9_gram1217_run0 := by decide +kernel

private def box17503_9_gram1217_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1217_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a1))).map Grid.toRows)
private def box17503_9_gram1217_run8 : Option (Grid 11) := box17503_9_gram1217_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1217_run8_eq : (box17503_9_gram1217_run0.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a1)) = box17503_9_gram1217_run8 := by decide +kernel

private def box17503_9_gram1217_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1217_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a8))).map Grid.toRows)
private def box17503_9_gram1217_run16 : Option (Grid 11) := box17503_9_gram1217_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1217_run16_eq : (box17503_9_gram1217_run8.bind (run row17503Orientation.signs 8 0x321032a921a993a89276a25172512130321097a8)) = box17503_9_gram1217_run16 := by decide +kernel

private def box17503_9_gram1217_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1217_run16.bind (run row17503Orientation.signs 2 0x321032a9))).map Grid.toRows)
private def box17503_9_gram1217_run24 : Option (Grid 11) := box17503_9_gram1217_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1217_run24_eq : (box17503_9_gram1217_run16.bind (run row17503Orientation.signs 2 0x321032a9)) = box17503_9_gram1217_run24 := by decide +kernel

private theorem box17503_9_gram1217_run : box17503_9_gram1216_left.bind (run row17503Orientation.signs 26 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a14381a25121a051a887a384a1a381a081) = box17503_9_gram1217_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a14381a25121a051a887a384a1a381a081 box17503_9_gram1217_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a1 box17503_9_gram1217_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x321032a921a993a89276a25172512130321097a8 box17503_9_gram1217_run16_eq (box17503_9_gram1217_run24_eq)))

def box17503_9_gram1217 : Tree 11 := .close 26 0x321032a921a993a89276a25172512130321097a832a882a58295a285a94387a175a192a14381a25121a051a887a384a1a381a081
private theorem box17503_9_gram1217_checked : box17503_9_gram1217.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1216_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1217_run (by decide +kernel)

private def box17503_9_gram1218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1216_right.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a28591a4a94384a154a192a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1218_run0 : Option (Grid 11) := box17503_9_gram1218_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1218_run0_eq : (box17503_9_gram1216_right.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a28591a4a94384a154a192a140a1a381a081)) = box17503_9_gram1218_run0 := by decide +kernel

private def box17503_9_gram1218_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1218_run0.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a285))).map Grid.toRows)
private def box17503_9_gram1218_run8 : Option (Grid 11) := box17503_9_gram1218_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1218_run8_eq : (box17503_9_gram1218_run0.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a285)) = box17503_9_gram1218_run8 := by decide +kernel

private def box17503_9_gram1218_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1218_run8.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a2514251))).map Grid.toRows)
private def box17503_9_gram1218_run16 : Option (Grid 11) := box17503_9_gram1218_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1218_run16_eq : (box17503_9_gram1218_run8.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a2514251)) = box17503_9_gram1218_run16 := by decide +kernel

private def box17503_9_gram1218_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1218_run16.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a5))).map Grid.toRows)
private def box17503_9_gram1218_run24 : Option (Grid 11) := box17503_9_gram1218_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1218_run24_eq : (box17503_9_gram1218_run16.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a5)) = box17503_9_gram1218_run24 := by decide +kernel

private def box17503_9_gram1218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1218_run24.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351))).map Grid.toRows)
private def box17503_9_gram1218_run32 : Option (Grid 11) := box17503_9_gram1218_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1218_run32_eq : (box17503_9_gram1218_run24.bind (run row17503Orientation.signs 8 0x8420421082a921a9409882a5a285a943905292a142a14351)) = box17503_9_gram1218_run32 := by decide +kernel

private def box17503_9_gram1218_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1218_run32.bind (run row17503Orientation.signs 4 0x8420421082a921a9))).map Grid.toRows)
private def box17503_9_gram1218_run40 : Option (Grid 11) := box17503_9_gram1218_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1218_run40_eq : (box17503_9_gram1218_run32.bind (run row17503Orientation.signs 4 0x8420421082a921a9)) = box17503_9_gram1218_run40 := by decide +kernel

private theorem box17503_9_gram1218_run : box17503_9_gram1216_right.bind (run row17503Orientation.signs 44 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a28591a4a94384a154a192a140a1a381a081) = box17503_9_gram1218_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a28591a4a94384a154a192a140a1a381a081 box17503_9_gram1218_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a285 box17503_9_gram1218_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a2514251 box17503_9_gram1218_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a5 box17503_9_gram1218_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x8420421082a921a9409882a5a285a943905292a142a14351 box17503_9_gram1218_run32_eq (box17503_9_gram1218_run40_eq)))))

def box17503_9_gram1218 : Tree 11 := .close 44 0x8420421082a921a9409882a5a285a943905292a142a14351a25150212130321095a893a832a882a58295a285a94354a192a14351a251425121a095a893a853a851a850a88295a28591a4a94384a154a192a140a1a381a081
private theorem box17503_9_gram1218_checked : box17503_9_gram1218.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1216_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1218_run (by decide +kernel)

def box17503_9_gram1216 : Tree 11 := .split 20 0x93a88295a94392a195a893a8a943a251215093a8a9434381503193a853a891a851a8a94384a1a381 1 10 (129358459992259) box17503_9_gram1217 box17503_9_gram1218
private theorem box17503_9_gram1216_checked : box17503_9_gram1216.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1215_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1216_run box17503_9_gram1216_left_eq box17503_9_gram1216_right_eq box17503_9_gram1217_checked box17503_9_gram1218_checked

private def box17503_9_gram1219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1215_right.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram1219_run0 : Option (Grid 11) := box17503_9_gram1219_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run0_eq : (box17503_9_gram1215_right.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081)) = box17503_9_gram1219_run0 := by decide +kernel

private def box17503_9_gram1219_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run0.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251))).map Grid.toRows)
private def box17503_9_gram1219_run8 : Option (Grid 11) := box17503_9_gram1219_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run8_eq : (box17503_9_gram1219_run0.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251)) = box17503_9_gram1219_run8 := by decide +kernel

private def box17503_9_gram1219_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run8.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a943))).map Grid.toRows)
private def box17503_9_gram1219_run16 : Option (Grid 11) := box17503_9_gram1219_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run16_eq : (box17503_9_gram1219_run8.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a943)) = box17503_9_gram1219_run16 := by decide +kernel

private def box17503_9_gram1219_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run16.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285))).map Grid.toRows)
private def box17503_9_gram1219_run24 : Option (Grid 11) := box17503_9_gram1219_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run24_eq : (box17503_9_gram1219_run16.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285)) = box17503_9_gram1219_run24 := by decide +kernel

private def box17503_9_gram1219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run24.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285))).map Grid.toRows)
private def box17503_9_gram1219_run32 : Option (Grid 11) := box17503_9_gram1219_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run32_eq : (box17503_9_gram1219_run24.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285)) = box17503_9_gram1219_run32 := by decide +kernel

private def box17503_9_gram1219_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run32.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285))).map Grid.toRows)
private def box17503_9_gram1219_run40 : Option (Grid 11) := box17503_9_gram1219_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run40_eq : (box17503_9_gram1219_run32.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285)) = box17503_9_gram1219_run40 := by decide +kernel

private def box17503_9_gram1219_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run40.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130))).map Grid.toRows)
private def box17503_9_gram1219_run48 : Option (Grid 11) := box17503_9_gram1219_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run48_eq : (box17503_9_gram1219_run40.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130)) = box17503_9_gram1219_run48 := by decide +kernel

private def box17503_9_gram1219_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run48.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a8))).map Grid.toRows)
private def box17503_9_gram1219_run56 : Option (Grid 11) := box17503_9_gram1219_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run56_eq : (box17503_9_gram1219_run48.bind (run row17503Orientation.signs 8 0x321021a4429392a14381a251a94184909180913021304210321093a8)) = box17503_9_gram1219_run56 := by decide +kernel

private def box17503_9_gram1219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1219_run56.bind (run row17503Orientation.signs 6 0x321021a4429392a14381a251))).map Grid.toRows)
private def box17503_9_gram1219_run64 : Option (Grid 11) := box17503_9_gram1219_run64Rows.map Grid.ofRows
private theorem box17503_9_gram1219_run64_eq : (box17503_9_gram1219_run56.bind (run row17503Orientation.signs 6 0x321021a4429392a14381a251)) = box17503_9_gram1219_run64 := by decide +kernel

private theorem box17503_9_gram1219_run : box17503_9_gram1215_right.bind (run row17503Orientation.signs 70 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081) = box17503_9_gram1219_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081 box17503_9_gram1219_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a251 box17503_9_gram1219_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a943 box17503_9_gram1219_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285 box17503_9_gram1219_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285 box17503_9_gram1219_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285 box17503_9_gram1219_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130 box17503_9_gram1219_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x321021a4429392a14381a251a94184909180913021304210321093a8 box17503_9_gram1219_run56_eq (box17503_9_gram1219_run64_eq))))))))

def box17503_9_gram1219 : Tree 11 := .close 70 0x321021a4429392a14381a251a94184909180913021304210321093a832a8409882a5905292a1a25150212130321032a8a2512130321032a88295a285a25182a02130321095a832a88295a285a943a25182a021a095a893a88295a285a9439043a25121a095a893a88295a94392a1a25121a095a893a8a9434381a25193a851a850a8a94384a140a1a381a081
private theorem box17503_9_gram1219_checked : box17503_9_gram1219.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1215_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1219_run (by decide +kernel)

def box17503_9_gram1215 : Tree 11 := .split 7 0x43819031954384a1938143818031 8 10 (-79061787557319) box17503_9_gram1216 box17503_9_gram1219
private theorem box17503_9_gram1215_checked : box17503_9_gram1215.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1214_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1215_run box17503_9_gram1215_left_eq box17503_9_gram1215_right_eq box17503_9_gram1216_checked box17503_9_gram1219_checked

private def box17503_9_gram1220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1214_right.bind (run row17503Orientation.signs 7 0x9031954350a193814381a0818031))).map Grid.toRows)
private def box17503_9_gram1220_run0 : Option (Grid 11) := box17503_9_gram1220_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1220_run0_eq : (box17503_9_gram1214_right.bind (run row17503Orientation.signs 7 0x9031954350a193814381a0818031)) = box17503_9_gram1220_run0 := by decide +kernel

private theorem box17503_9_gram1220_run : box17503_9_gram1214_right.bind (run row17503Orientation.signs 7 0x9031954350a193814381a0818031) = box17503_9_gram1220_run0 :=
  box17503_9_gram1220_run0_eq

private def box17503_9_gram1220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1220_run0 0 0 8 10 (-79061787557319) false).map Grid.toRows)
private def box17503_9_gram1220_left : Option (Grid 11) := box17503_9_gram1220_leftRows.map Grid.ofRows
private theorem box17503_9_gram1220_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1220_run0 0 0 8 10 (-79061787557319) false = box17503_9_gram1220_left := by decide +kernel

private def box17503_9_gram1220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1220_run0 0 0 8 10 (-79061787557319) true).map Grid.toRows)
private def box17503_9_gram1220_right : Option (Grid 11) := box17503_9_gram1220_rightRows.map Grid.ofRows
private theorem box17503_9_gram1220_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1220_run0 0 0 8 10 (-79061787557319) true = box17503_9_gram1220_right := by decide +kernel

private def box17503_9_gram1221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1220_left.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251a941215053a891a851a850a8a381a081))).map Grid.toRows)
private def box17503_9_gram1221_run0 : Option (Grid 11) := box17503_9_gram1221_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run0_eq : (box17503_9_gram1220_left.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251a941215053a891a851a850a8a381a081)) = box17503_9_gram1221_run0 := by decide +kernel

private def box17503_9_gram1221_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run0.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251))).map Grid.toRows)
private def box17503_9_gram1221_run8 : Option (Grid 11) := box17503_9_gram1221_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run8_eq : (box17503_9_gram1221_run0.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251)) = box17503_9_gram1221_run8 := by decide +kernel

private def box17503_9_gram1221_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run8.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a8659842968295924390814351))).map Grid.toRows)
private def box17503_9_gram1221_run16 : Option (Grid 11) := box17503_9_gram1221_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run16_eq : (box17503_9_gram1221_run8.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a8659842968295924390814351)) = box17503_9_gram1221_run16 := by decide +kernel

private def box17503_9_gram1221_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run16.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021))).map Grid.toRows)
private def box17503_9_gram1221_run24 : Option (Grid 11) := box17503_9_gram1221_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run24_eq : (box17503_9_gram1221_run16.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021)) = box17503_9_gram1221_run24 := by decide +kernel

private def box17503_9_gram1221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run24.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295))).map Grid.toRows)
private def box17503_9_gram1221_run32 : Option (Grid 11) := box17503_9_gram1221_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run32_eq : (box17503_9_gram1221_run24.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295)) = box17503_9_gram1221_run32 := by decide +kernel

private def box17503_9_gram1221_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run32.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a94182316521))).map Grid.toRows)
private def box17503_9_gram1221_run40 : Option (Grid 11) := box17503_9_gram1221_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run40_eq : (box17503_9_gram1221_run32.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a19081a27172616451a251a94182316521)) = box17503_9_gram1221_run40 := by decide +kernel

private def box17503_9_gram1221_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run40.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a1))).map Grid.toRows)
private def box17503_9_gram1221_run48 : Option (Grid 11) := box17503_9_gram1221_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run48_eq : (box17503_9_gram1221_run40.bind (run row17503Orientation.signs 8 0x8064409386926492609260828652905292a142a1)) = box17503_9_gram1221_run48 := by decide +kernel

private def box17503_9_gram1221_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1221_run48.bind (run row17503Orientation.signs 2 0x80644093))).map Grid.toRows)
private def box17503_9_gram1221_run56 : Option (Grid 11) := box17503_9_gram1221_run56Rows.map Grid.ofRows
private theorem box17503_9_gram1221_run56_eq : (box17503_9_gram1221_run48.bind (run row17503Orientation.signs 2 0x80644093)) = box17503_9_gram1221_run56 := by decide +kernel

private theorem box17503_9_gram1221_run : box17503_9_gram1220_left.bind (run row17503Orientation.signs 58 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251a941215053a891a851a850a8a381a081) = box17503_9_gram1221_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251a941215053a891a851a850a8a381a081 box17503_9_gram1221_run0_eq (run_from_eq row17503Orientation.signs 8 42 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251 box17503_9_gram1221_run8_eq (run_from_eq row17503Orientation.signs 8 34 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a8659842968295924390814351 box17503_9_gram1221_run16_eq (run_from_eq row17503Orientation.signs 8 26 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021 box17503_9_gram1221_run24_eq (run_from_eq row17503Orientation.signs 8 18 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295 box17503_9_gram1221_run32_eq (run_from_eq row17503Orientation.signs 8 10 0x8064409386926492609260828652905292a142a19081a27172616451a251a94182316521 box17503_9_gram1221_run40_eq (run_from_eq row17503Orientation.signs 8 2 0x8064409386926492609260828652905292a142a1 box17503_9_gram1221_run48_eq (box17503_9_gram1221_run56_eq)))))))

def box17503_9_gram1221 : Tree 11 := .close 58 0x8064409386926492609260828652905292a142a19081a27172616451a251a9418231652150218490918021306120321032a88295a28561949052605292a1a25140315021213032a86598429682959243908143514251321064a995a893a854a192a1a251a941215053a891a851a850a8a381a081
private theorem box17503_9_gram1221_checked : box17503_9_gram1221.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1220_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1221_run (by decide +kernel)

private def box17503_9_gram1222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1220_right.bind (run row17503Orientation.signs 8 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081a251a941215053a891a851a850a8a381))).map Grid.toRows)
private def box17503_9_gram1222_run0 : Option (Grid 11) := box17503_9_gram1222_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1222_run0_eq : (box17503_9_gram1220_right.bind (run row17503Orientation.signs 8 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081a251a941215053a891a851a850a8a381)) = box17503_9_gram1222_run0 := by decide +kernel

private def box17503_9_gram1222_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1222_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081))).map Grid.toRows)
private def box17503_9_gram1222_run8 : Option (Grid 11) := box17503_9_gram1222_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1222_run8_eq : (box17503_9_gram1222_run0.bind (run row17503Orientation.signs 8 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081)) = box17503_9_gram1222_run8 := by decide +kernel

private def box17503_9_gram1222_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1222_run8.bind (run row17503Orientation.signs 6 0xa285829592a1a28595a88295))).map Grid.toRows)
private def box17503_9_gram1222_run16 : Option (Grid 11) := box17503_9_gram1222_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1222_run16_eq : (box17503_9_gram1222_run8.bind (run row17503Orientation.signs 6 0xa285829592a1a28595a88295)) = box17503_9_gram1222_run16 := by decide +kernel

private theorem box17503_9_gram1222_run : box17503_9_gram1220_right.bind (run row17503Orientation.signs 22 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081a251a941215053a891a851a850a8a381) = box17503_9_gram1222_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081a251a941215053a891a851a850a8a381 box17503_9_gram1222_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081 box17503_9_gram1222_run8_eq (box17503_9_gram1222_run16_eq))

private def box17503_9_gram1222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1222_run16 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram1222_left : Option (Grid 11) := box17503_9_gram1222_leftRows.map Grid.ofRows
private theorem box17503_9_gram1222_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1222_run16 0 0 1 10 (129358459992259) false = box17503_9_gram1222_left := by decide +kernel

private def box17503_9_gram1222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1222_run16 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram1222_right : Option (Grid 11) := box17503_9_gram1222_rightRows.map Grid.ofRows
private theorem box17503_9_gram1222_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1222_run16 0 0 1 10 (129358459992259) true = box17503_9_gram1222_right := by decide +kernel

private def box17503_9_gram1223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1222_left.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a851a86598829584a192a1a381a251a941))).map Grid.toRows)
private def box17503_9_gram1223_run0 : Option (Grid 11) := box17503_9_gram1223_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1223_run0_eq : (box17503_9_gram1222_left.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a851a86598829584a192a1a381a251a941)) = box17503_9_gram1223_run0 := by decide +kernel

private def box17503_9_gram1223_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1223_run0.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a8))).map Grid.toRows)
private def box17503_9_gram1223_run8 : Option (Grid 11) := box17503_9_gram1223_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1223_run8_eq : (box17503_9_gram1223_run0.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a8)) = box17503_9_gram1223_run8 := by decide +kernel

private def box17503_9_gram1223_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1223_run8.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052))).map Grid.toRows)
private def box17503_9_gram1223_run16 : Option (Grid 11) := box17503_9_gram1223_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1223_run16_eq : (box17503_9_gram1223_run8.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052)) = box17503_9_gram1223_run16 := by decide +kernel

private def box17503_9_gram1223_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1223_run16.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a941823140316521502191802130))).map Grid.toRows)
private def box17503_9_gram1223_run24 : Option (Grid 11) := box17503_9_gram1223_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1223_run24_eq : (box17503_9_gram1223_run16.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451a251a941823140316521502191802130)) = box17503_9_gram1223_run24 := by decide +kernel

private def box17503_9_gram1223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1223_run24.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451))).map Grid.toRows)
private def box17503_9_gram1223_run32 : Option (Grid 11) := box17503_9_gram1223_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1223_run32_eq : (box17503_9_gram1223_run24.bind (run row17503Orientation.signs 8 0x8064409386926092608286529052605292a19081a27172616451)) = box17503_9_gram1223_run32 := by decide +kernel

private def box17503_9_gram1223_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1223_run32.bind (run row17503Orientation.signs 5 0x80644093869260926082))).map Grid.toRows)
private def box17503_9_gram1223_run40 : Option (Grid 11) := box17503_9_gram1223_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1223_run40_eq : (box17503_9_gram1223_run32.bind (run row17503Orientation.signs 5 0x80644093869260926082)) = box17503_9_gram1223_run40 := by decide +kernel

private theorem box17503_9_gram1223_run : box17503_9_gram1222_left.bind (run row17503Orientation.signs 45 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a851a86598829584a192a1a381a251a941) = box17503_9_gram1223_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a851a86598829584a192a1a381a251a941 box17503_9_gram1223_run0_eq (run_from_eq row17503Orientation.signs 8 29 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a8 box17503_9_gram1223_run8_eq (run_from_eq row17503Orientation.signs 8 21 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052 box17503_9_gram1223_run16_eq (run_from_eq row17503Orientation.signs 8 13 0x8064409386926092608286529052605292a19081a27172616451a251a941823140316521502191802130 box17503_9_gram1223_run24_eq (run_from_eq row17503Orientation.signs 8 5 0x8064409386926092608286529052605292a19081a27172616451 box17503_9_gram1223_run32_eq (box17503_9_gram1223_run40_eq)))))

def box17503_9_gram1223 : Tree 11 := .close 45 0x8064409386926092608286529052605292a19081a27172616451a251a9418231403165215021918021306120321032a8509882a5829561949052605292a1a2515021213064a995a832a851a86598829584a192a1a381a251a941
private theorem box17503_9_gram1223_checked : box17503_9_gram1223.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1222_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1223_run (by decide +kernel)

private def box17503_9_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1222_right.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a861a851a8829591a451a4a94392a1a381))).map Grid.toRows)
private def box17503_9_gram1224_run0 : Option (Grid 11) := box17503_9_gram1224_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1224_run0_eq : (box17503_9_gram1222_right.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a861a851a8829591a451a4a94392a1a381)) = box17503_9_gram1224_run0 := by decide +kernel

private def box17503_9_gram1224_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1224_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a8))).map Grid.toRows)
private def box17503_9_gram1224_run8 : Option (Grid 11) := box17503_9_gram1224_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1224_run8_eq : (box17503_9_gram1224_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a8)) = box17503_9_gram1224_run8 := by decide +kernel

private def box17503_9_gram1224_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1224_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a94191802130321032a882a5829561949052))).map Grid.toRows)
private def box17503_9_gram1224_run16 : Option (Grid 11) := box17503_9_gram1224_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1224_run16_eq : (box17503_9_gram1224_run8.bind (run row17503Orientation.signs 8 0xa291a2717261a2519251a94191802130321032a882a5829561949052)) = box17503_9_gram1224_run16 := by decide +kernel

private def box17503_9_gram1224_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1224_run16.bind (run row17503Orientation.signs 6 0xa291a2717261a2519251a941))).map Grid.toRows)
private def box17503_9_gram1224_run24 : Option (Grid 11) := box17503_9_gram1224_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1224_run24_eq : (box17503_9_gram1224_run16.bind (run row17503Orientation.signs 6 0xa291a2717261a2519251a941)) = box17503_9_gram1224_run24 := by decide +kernel

private theorem box17503_9_gram1224_run : box17503_9_gram1222_right.bind (run row17503Orientation.signs 30 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a861a851a8829591a451a4a94392a1a381) = box17503_9_gram1224_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a861a851a8829591a451a4a94392a1a381 box17503_9_gram1224_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a8 box17503_9_gram1224_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a2717261a2519251a94191802130321032a882a5829561949052 box17503_9_gram1224_run16_eq (box17503_9_gram1224_run24_eq)))

def box17503_9_gram1224 : Tree 11 := .close 30 0xa291a2717261a2519251a94191802130321032a882a582956194905292a19081a2515021213064a995a832a861a851a8829591a451a4a94392a1a381
private theorem box17503_9_gram1224_checked : box17503_9_gram1224.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1222_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1224_run (by decide +kernel)

def box17503_9_gram1222 : Tree 11 := .split 22 0xa285829592a1a28595a88295a9434351321095a893a854a192a19081a251a941215053a891a851a850a8a381 1 10 (129358459992259) box17503_9_gram1223 box17503_9_gram1224
private theorem box17503_9_gram1222_checked : box17503_9_gram1222.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1220_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1222_run box17503_9_gram1222_left_eq box17503_9_gram1222_right_eq box17503_9_gram1223_checked box17503_9_gram1224_checked

def box17503_9_gram1220 : Tree 11 := .split 7 0x9031954350a193814381a0818031 8 10 (-79061787557319) box17503_9_gram1221 box17503_9_gram1222
private theorem box17503_9_gram1220_checked : box17503_9_gram1220.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1214_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1220_run box17503_9_gram1220_left_eq box17503_9_gram1220_right_eq box17503_9_gram1221_checked box17503_9_gram1222_checked

def box17503_9_gram1214 : Tree 11 := .split 5 0x54a1a94153a891a851a8 1 8 (186321595754437) box17503_9_gram1215 box17503_9_gram1220
private theorem box17503_9_gram1214_checked : box17503_9_gram1214.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1206_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1214_run box17503_9_gram1214_left_eq box17503_9_gram1214_right_eq box17503_9_gram1215_checked box17503_9_gram1220_checked

def box17503_9_gram1206 : Tree 11 := .split 2 0x54a1a371 8 10 (-85348871611687) box17503_9_gram1207 box17503_9_gram1214
private theorem box17503_9_gram1206_checked : box17503_9_gram1206.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1205_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1206_run box17503_9_gram1206_left_eq box17503_9_gram1206_right_eq box17503_9_gram1207_checked box17503_9_gram1214_checked

private def box17503_9_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1205_right.bind (run row17503Orientation.signs 8 0x954354a150a19381438153a891a891a451a484a1a081a371))).map Grid.toRows)
private def box17503_9_gram1225_run0 : Option (Grid 11) := box17503_9_gram1225_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1225_run0_eq : (box17503_9_gram1205_right.bind (run row17503Orientation.signs 8 0x954354a150a19381438153a891a891a451a484a1a081a371)) = box17503_9_gram1225_run0 := by decide +kernel

private def box17503_9_gram1225_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1225_run0.bind (run row17503Orientation.signs 4 0x954354a150a19381))).map Grid.toRows)
private def box17503_9_gram1225_run8 : Option (Grid 11) := box17503_9_gram1225_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1225_run8_eq : (box17503_9_gram1225_run0.bind (run row17503Orientation.signs 4 0x954354a150a19381)) = box17503_9_gram1225_run8 := by decide +kernel

private theorem box17503_9_gram1225_run : box17503_9_gram1205_right.bind (run row17503Orientation.signs 12 0x954354a150a19381438153a891a891a451a484a1a081a371) = box17503_9_gram1225_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x954354a150a19381438153a891a891a451a484a1a081a371 box17503_9_gram1225_run0_eq (box17503_9_gram1225_run8_eq)

private def box17503_9_gram1225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1225_run8 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram1225_left : Option (Grid 11) := box17503_9_gram1225_leftRows.map Grid.ofRows
private theorem box17503_9_gram1225_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1225_run8 0 0 8 10 (-85348871611687) false = box17503_9_gram1225_left := by decide +kernel

private def box17503_9_gram1225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1225_run8 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram1225_right : Option (Grid 11) := box17503_9_gram1225_rightRows.map Grid.ofRows
private theorem box17503_9_gram1225_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1225_run8 0 0 8 10 (-85348871611687) true = box17503_9_gram1225_right := by decide +kernel

private def box17503_9_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1225_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a31091a861a851a886a787a184a140a1a081))).map Grid.toRows)
private def box17503_9_gram1226_run0 : Option (Grid 11) := box17503_9_gram1226_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1226_run0_eq : (box17503_9_gram1225_left.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a31091a861a851a886a787a184a140a1a081)) = box17503_9_gram1226_run0 := by decide +kernel

private def box17503_9_gram1226_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1226_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a310))).map Grid.toRows)
private def box17503_9_gram1226_run8 : Option (Grid 11) := box17503_9_gram1226_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1226_run8_eq : (box17503_9_gram1226_run0.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a310)) = box17503_9_gram1226_run8 := by decide +kernel

private def box17503_9_gram1226_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1226_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194))).map Grid.toRows)
private def box17503_9_gram1226_run16 : Option (Grid 11) := box17503_9_gram1226_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1226_run16_eq : (box17503_9_gram1226_run8.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194)) = box17503_9_gram1226_run16 := by decide +kernel

private def box17503_9_gram1226_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1226_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a251))).map Grid.toRows)
private def box17503_9_gram1226_run24 : Option (Grid 11) := box17503_9_gram1226_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1226_run24_eq : (box17503_9_gram1226_run16.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a251)) = box17503_9_gram1226_run24 := by decide +kernel

private def box17503_9_gram1226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1226_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a251648021303210))).map Grid.toRows)
private def box17503_9_gram1226_run32 : Option (Grid 11) := box17503_9_gram1226_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1226_run32_eq : (box17503_9_gram1226_run24.bind (run row17503Orientation.signs 8 0xa251a2412130321032a8429682a5829592a1a251648021303210)) = box17503_9_gram1226_run32 := by decide +kernel

private def box17503_9_gram1226_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1226_run32.bind (run row17503Orientation.signs 5 0xa251a2412130321032a8))).map Grid.toRows)
private def box17503_9_gram1226_run40 : Option (Grid 11) := box17503_9_gram1226_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1226_run40_eq : (box17503_9_gram1226_run32.bind (run row17503Orientation.signs 5 0xa251a2412130321032a8)) = box17503_9_gram1226_run40 := by decide +kernel

private theorem box17503_9_gram1226_run : box17503_9_gram1225_left.bind (run row17503Orientation.signs 45 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a31091a861a851a886a787a184a140a1a081) = box17503_9_gram1226_run40 :=
  run_from_eq row17503Orientation.signs 8 37 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a31091a861a851a886a787a184a140a1a081 box17503_9_gram1226_run0_eq (run_from_eq row17503Orientation.signs 8 29 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a310 box17503_9_gram1226_run8_eq (run_from_eq row17503Orientation.signs 8 21 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194 box17503_9_gram1226_run16_eq (run_from_eq row17503Orientation.signs 8 13 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a251 box17503_9_gram1226_run24_eq (run_from_eq row17503Orientation.signs 8 5 0xa251a2412130321032a8429682a5829592a1a251648021303210 box17503_9_gram1226_run32_eq (box17503_9_gram1226_run40_eq)))))

def box17503_9_gram1226 : Tree 11 := .close 45 0xa251a2412130321032a8429682a5829592a1a25164802130321032a88295a2859243605286714351a25142512150659851984296829592856194503164a995a893a853a854a1a941a31091a861a851a886a787a184a140a1a081
private theorem box17503_9_gram1226_checked : box17503_9_gram1226.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1225_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1226_run (by decide +kernel)

private def box17503_9_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1225_right.bind (run row17503Orientation.signs 5 0x95a893a8a941903191a8))).map Grid.toRows)
private def box17503_9_gram1227_run0 : Option (Grid 11) := box17503_9_gram1227_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1227_run0_eq : (box17503_9_gram1225_right.bind (run row17503Orientation.signs 5 0x95a893a8a941903191a8)) = box17503_9_gram1227_run0 := by decide +kernel

private theorem box17503_9_gram1227_run : box17503_9_gram1225_right.bind (run row17503Orientation.signs 5 0x95a893a8a941903191a8) = box17503_9_gram1227_run0 :=
  box17503_9_gram1227_run0_eq

private def box17503_9_gram1227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1227_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram1227_left : Option (Grid 11) := box17503_9_gram1227_leftRows.map Grid.ofRows
private theorem box17503_9_gram1227_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1227_run0 0 0 1 8 (186321595754437) false = box17503_9_gram1227_left := by decide +kernel

private def box17503_9_gram1227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1227_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram1227_right : Option (Grid 11) := box17503_9_gram1227_rightRows.map Grid.ofRows
private theorem box17503_9_gram1227_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1227_run0 0 0 1 8 (186321595754437) true = box17503_9_gram1227_right := by decide +kernel

private def box17503_9_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1227_left.bind (run row17503Orientation.signs 8 0xa285829592a1a251215051a850a8a08190818031))).map Grid.toRows)
private def box17503_9_gram1228_run0 : Option (Grid 11) := box17503_9_gram1228_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1228_run0_eq : (box17503_9_gram1227_left.bind (run row17503Orientation.signs 8 0xa285829592a1a251215051a850a8a08190818031)) = box17503_9_gram1228_run0 := by decide +kernel

private def box17503_9_gram1228_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1228_run0.bind (run row17503Orientation.signs 2 0xa2858295))).map Grid.toRows)
private def box17503_9_gram1228_run8 : Option (Grid 11) := box17503_9_gram1228_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1228_run8_eq : (box17503_9_gram1228_run0.bind (run row17503Orientation.signs 2 0xa2858295)) = box17503_9_gram1228_run8 := by decide +kernel

private theorem box17503_9_gram1228_run : box17503_9_gram1227_left.bind (run row17503Orientation.signs 10 0xa285829592a1a251215051a850a8a08190818031) = box17503_9_gram1228_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa285829592a1a251215051a850a8a08190818031 box17503_9_gram1228_run0_eq (box17503_9_gram1228_run8_eq)

private def box17503_9_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1228_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram1228_left : Option (Grid 11) := box17503_9_gram1228_leftRows.map Grid.ofRows
private theorem box17503_9_gram1228_left_eq : splitChild? row17503Orientation.signs box17503_9_gram1228_run8 0 0 1 10 (141932628100995) false = box17503_9_gram1228_left := by decide +kernel

private def box17503_9_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram1228_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram1228_right : Option (Grid 11) := box17503_9_gram1228_rightRows.map Grid.ofRows
private theorem box17503_9_gram1228_right_eq : splitChild? row17503Orientation.signs box17503_9_gram1228_run8 0 0 1 10 (141932628100995) true = box17503_9_gram1228_right := by decide +kernel

private def box17503_9_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1228_left.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8829584a192a140a1a381a251a941a031))).map Grid.toRows)
private def box17503_9_gram1229_run0 : Option (Grid 11) := box17503_9_gram1229_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run0_eq : (box17503_9_gram1228_left.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8829584a192a140a1a381a251a941a031)) = box17503_9_gram1229_run0 := by decide +kernel

private def box17503_9_gram1229_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1229_run0.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8))).map Grid.toRows)
private def box17503_9_gram1229_run8 : Option (Grid 11) := box17503_9_gram1229_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run8_eq : (box17503_9_gram1229_run0.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8)) = box17503_9_gram1229_run8 := by decide +kernel

private def box17503_9_gram1229_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1229_run8.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a2855043))).map Grid.toRows)
private def box17503_9_gram1229_run16 : Option (Grid 11) := box17503_9_gram1229_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run16_eq : (box17503_9_gram1229_run8.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a2855043)) = box17503_9_gram1229_run16 := by decide +kernel

private def box17503_9_gram1229_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1229_run16.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a5))).map Grid.toRows)
private def box17503_9_gram1229_run24 : Option (Grid 11) := box17503_9_gram1229_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run24_eq : (box17503_9_gram1229_run16.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a5)) = box17503_9_gram1229_run24 := by decide +kernel

private def box17503_9_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1229_run24.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295))).map Grid.toRows)
private def box17503_9_gram1229_run32 : Option (Grid 11) := box17503_9_gram1229_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run32_eq : (box17503_9_gram1229_run24.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295)) = box17503_9_gram1229_run32 := by decide +kernel

private def box17503_9_gram1229_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1229_run32.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5))).map Grid.toRows)
private def box17503_9_gram1229_run40 : Option (Grid 11) := box17503_9_gram1229_run40Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run40_eq : (box17503_9_gram1229_run32.bind (run row17503Orientation.signs 8 0x832132802130321082a932a921a993a882a5)) = box17503_9_gram1229_run40 := by decide +kernel

private def box17503_9_gram1229_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1229_run40.bind (run row17503Orientation.signs 1 0x8321))).map Grid.toRows)
private def box17503_9_gram1229_run48 : Option (Grid 11) := box17503_9_gram1229_run48Rows.map Grid.ofRows
private theorem box17503_9_gram1229_run48_eq : (box17503_9_gram1229_run40.bind (run row17503Orientation.signs 1 0x8321)) = box17503_9_gram1229_run48 := by decide +kernel

private theorem box17503_9_gram1229_run : box17503_9_gram1228_left.bind (run row17503Orientation.signs 49 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8829584a192a140a1a381a251a941a031) = box17503_9_gram1229_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8829584a192a140a1a381a251a941a031 box17503_9_gram1229_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8 box17503_9_gram1229_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a2855043 box17503_9_gram1229_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a5 box17503_9_gram1229_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295 box17503_9_gram1229_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x832132802130321082a932a921a993a882a5 box17503_9_gram1229_run40_eq (box17503_9_gram1229_run48_eq))))))

def box17503_9_gram1229 : Tree 11 := .close 49 0x832132802130321082a932a921a993a882a5a251a94191802130321032a882a58295a285905292a1a2512130321032a882a58295a28592a1a25121508295a285504354a192a14381a251215095a853a851a8829584a192a140a1a381a251a941a031
private theorem box17503_9_gram1229_checked : box17503_9_gram1229.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1228_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1229_run (by decide +kernel)

private def box17503_9_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1228_right.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a851a850a851a4718387a1a381a081a941))).map Grid.toRows)
private def box17503_9_gram1230_run0 : Option (Grid 11) := box17503_9_gram1230_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1230_run0_eq : (box17503_9_gram1228_right.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a851a850a851a4718387a1a381a081a941)) = box17503_9_gram1230_run0 := by decide +kernel

private def box17503_9_gram1230_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1230_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a8))).map Grid.toRows)
private def box17503_9_gram1230_run8 : Option (Grid 11) := box17503_9_gram1230_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1230_run8_eq : (box17503_9_gram1230_run0.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a8)) = box17503_9_gram1230_run8 := by decide +kernel

private def box17503_9_gram1230_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1230_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a4))).map Grid.toRows)
private def box17503_9_gram1230_run16 : Option (Grid 11) := box17503_9_gram1230_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1230_run16_eq : (box17503_9_gram1230_run8.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a4)) = box17503_9_gram1230_run16 := by decide +kernel

private def box17503_9_gram1230_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1230_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251))).map Grid.toRows)
private def box17503_9_gram1230_run24 : Option (Grid 11) := box17503_9_gram1230_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1230_run24_eq : (box17503_9_gram1230_run16.bind (run row17503Orientation.signs 8 0x312032a8217682a5829561946152a2517251)) = box17503_9_gram1230_run24 := by decide +kernel

private def box17503_9_gram1230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1230_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_9_gram1230_run32 : Option (Grid 11) := box17503_9_gram1230_run32Rows.map Grid.ofRows
private theorem box17503_9_gram1230_run32_eq : (box17503_9_gram1230_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_9_gram1230_run32 := by decide +kernel

private theorem box17503_9_gram1230_run : box17503_9_gram1228_right.bind (run row17503Orientation.signs 33 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a851a850a851a4718387a1a381a081a941) = box17503_9_gram1230_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a851a850a851a4718387a1a381a081a941 box17503_9_gram1230_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a8 box17503_9_gram1230_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a4 box17503_9_gram1230_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a8217682a5829561946152a2517251 box17503_9_gram1230_run24_eq (box17503_9_gram1230_run32_eq))))

def box17503_9_gram1230 : Tree 11 := .close 33 0x312032a8217682a5829561946152a25172512130321064a995a832a86598829591a492a375a1a251a941215095a893a891a851a850a851a4718387a1a381a081a941
private theorem box17503_9_gram1230_checked : box17503_9_gram1230.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1228_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1230_run (by decide +kernel)

def box17503_9_gram1228 : Tree 11 := .split 10 0xa285829592a1a251215051a850a8a08190818031 1 10 (141932628100995) box17503_9_gram1229 box17503_9_gram1230
private theorem box17503_9_gram1228_checked : box17503_9_gram1228.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1227_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1228_run box17503_9_gram1228_left_eq box17503_9_gram1228_right_eq box17503_9_gram1229_checked box17503_9_gram1230_checked

private def box17503_9_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1227_right.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a851a850a8a943a3814381a08184318031))).map Grid.toRows)
private def box17503_9_gram1231_run0 : Option (Grid 11) := box17503_9_gram1231_run0Rows.map Grid.ofRows
private theorem box17503_9_gram1231_run0_eq : (box17503_9_gram1227_right.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a851a850a8a943a3814381a08184318031)) = box17503_9_gram1231_run0 := by decide +kernel

private def box17503_9_gram1231_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1231_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a8))).map Grid.toRows)
private def box17503_9_gram1231_run8 : Option (Grid 11) := box17503_9_gram1231_run8Rows.map Grid.ofRows
private theorem box17503_9_gram1231_run8_eq : (box17503_9_gram1231_run0.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a8)) = box17503_9_gram1231_run8 := by decide +kernel

private def box17503_9_gram1231_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1231_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a2512130321095a8329592a1))).map Grid.toRows)
private def box17503_9_gram1231_run16 : Option (Grid 11) := box17503_9_gram1231_run16Rows.map Grid.ofRows
private theorem box17503_9_gram1231_run16_eq : (box17503_9_gram1231_run8.bind (run row17503Orientation.signs 8 0x312021a932a882a58295a2512130321095a8329592a1)) = box17503_9_gram1231_run16 := by decide +kernel

private def box17503_9_gram1231_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram1231_run16.bind (run row17503Orientation.signs 3 0x312021a932a8))).map Grid.toRows)
private def box17503_9_gram1231_run24 : Option (Grid 11) := box17503_9_gram1231_run24Rows.map Grid.ofRows
private theorem box17503_9_gram1231_run24_eq : (box17503_9_gram1231_run16.bind (run row17503Orientation.signs 3 0x312021a932a8)) = box17503_9_gram1231_run24 := by decide +kernel

private theorem box17503_9_gram1231_run : box17503_9_gram1227_right.bind (run row17503Orientation.signs 27 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a851a850a8a943a3814381a08184318031) = box17503_9_gram1231_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a851a850a8a943a3814381a08184318031 box17503_9_gram1231_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a8 box17503_9_gram1231_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a932a882a58295a2512130321095a8329592a1 box17503_9_gram1231_run16_eq (box17503_9_gram1231_run24_eq)))

def box17503_9_gram1231 : Tree 11 := .close 27 0x312021a932a882a58295a2512130321095a8329592a19381a251a9412150a21095a853a891a851a850a8a943a3814381a08184318031
private theorem box17503_9_gram1231_checked : box17503_9_gram1231.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1227_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram1231_run (by decide +kernel)

def box17503_9_gram1227 : Tree 11 := .split 5 0x95a893a8a941903191a8 1 8 (186321595754437) box17503_9_gram1228 box17503_9_gram1231
private theorem box17503_9_gram1227_checked : box17503_9_gram1227.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1225_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1227_run box17503_9_gram1227_left_eq box17503_9_gram1227_right_eq box17503_9_gram1228_checked box17503_9_gram1231_checked

def box17503_9_gram1225 : Tree 11 := .split 12 0x954354a150a19381438153a891a891a451a484a1a081a371 8 10 (-85348871611687) box17503_9_gram1226 box17503_9_gram1227
private theorem box17503_9_gram1225_checked : box17503_9_gram1225.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1205_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1225_run box17503_9_gram1225_left_eq box17503_9_gram1225_right_eq box17503_9_gram1226_checked box17503_9_gram1227_checked

def box17503_9_gram1205 : Tree 11 := .split 2 0x51a88431 1 10 (135645544046627) box17503_9_gram1206 box17503_9_gram1225
theorem box17503_9_gram1205_checked : box17503_9_gram1205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram1179_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram1205_run box17503_9_gram1205_left_eq box17503_9_gram1205_right_eq box17503_9_gram1206_checked box17503_9_gram1225_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
