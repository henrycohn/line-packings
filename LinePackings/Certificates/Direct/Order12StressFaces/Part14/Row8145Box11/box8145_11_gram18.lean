module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box11.Bounds

/-! # Gram checks for row 8145 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_11_gram18_run : box8145_11_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram0_right

private def box8145_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram0_right 0 0 4 5 (110892962559343) false).map Grid.toRows)
private def box8145_11_gram18_left : Option (Grid 12) := box8145_11_gram18_leftRows.map Grid.ofRows
private theorem box8145_11_gram18_left_eq : splitChild? row8145Orientation.signs box8145_11_gram0_right 0 0 4 5 (110892962559343) false = box8145_11_gram18_left := by decide +kernel

private def box8145_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram0_right 0 0 4 5 (110892962559343) true).map Grid.toRows)
private def box8145_11_gram18_right : Option (Grid 12) := box8145_11_gram18_rightRows.map Grid.ofRows
private theorem box8145_11_gram18_right_eq : splitChild? row8145Orientation.signs box8145_11_gram0_right 0 0 4 5 (110892962559343) true = box8145_11_gram18_right := by decide +kernel

private theorem box8145_11_gram19_run : box8145_11_gram18_left.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram18_left :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram18_left

private def box8145_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram18_left 0 0 5 6 (108330507988080) false).map Grid.toRows)
private def box8145_11_gram19_left : Option (Grid 12) := box8145_11_gram19_leftRows.map Grid.ofRows
private theorem box8145_11_gram19_left_eq : splitChild? row8145Orientation.signs box8145_11_gram18_left 0 0 5 6 (108330507988080) false = box8145_11_gram19_left := by decide +kernel

private def box8145_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram18_left 0 0 5 6 (108330507988080) true).map Grid.toRows)
private def box8145_11_gram19_right : Option (Grid 12) := box8145_11_gram19_rightRows.map Grid.ofRows
private theorem box8145_11_gram19_right_eq : splitChild? row8145Orientation.signs box8145_11_gram18_left 0 0 5 6 (108330507988080) true = box8145_11_gram19_right := by decide +kernel

private def box8145_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram19_left.bind (run row8145Orientation.signs 2 0x82a5a265))).map Grid.toRows)
private def box8145_11_gram20_run0 : Option (Grid 12) := box8145_11_gram20_run0Rows.map Grid.ofRows
private theorem box8145_11_gram20_run0_eq : (box8145_11_gram19_left.bind (run row8145Orientation.signs 2 0x82a5a265)) = box8145_11_gram20_run0 := by decide +kernel

private theorem box8145_11_gram20_run : box8145_11_gram19_left.bind (run row8145Orientation.signs 2 0x82a5a265) = box8145_11_gram20_run0 :=
  box8145_11_gram20_run0_eq

private def box8145_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram20_run0 0 0 1 5 (137605077452749) false).map Grid.toRows)
private def box8145_11_gram20_left : Option (Grid 12) := box8145_11_gram20_leftRows.map Grid.ofRows
private theorem box8145_11_gram20_left_eq : splitChild? row8145Orientation.signs box8145_11_gram20_run0 0 0 1 5 (137605077452749) false = box8145_11_gram20_left := by decide +kernel

private def box8145_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram20_run0 0 0 1 5 (137605077452749) true).map Grid.toRows)
private def box8145_11_gram20_right : Option (Grid 12) := box8145_11_gram20_rightRows.map Grid.ofRows
private theorem box8145_11_gram20_right_eq : splitChild? row8145Orientation.signs box8145_11_gram20_run0 0 0 1 5 (137605077452749) true = box8145_11_gram20_right := by decide +kernel

private theorem box8145_11_gram21_run : box8145_11_gram20_left.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram20_left :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram20_left

private def box8145_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram20_left 0 0 4 5 (68194466482220) false).map Grid.toRows)
private def box8145_11_gram21_left : Option (Grid 12) := box8145_11_gram21_leftRows.map Grid.ofRows
private theorem box8145_11_gram21_left_eq : splitChild? row8145Orientation.signs box8145_11_gram20_left 0 0 4 5 (68194466482220) false = box8145_11_gram21_left := by decide +kernel

private def box8145_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram20_left 0 0 4 5 (68194466482220) true).map Grid.toRows)
private def box8145_11_gram21_right : Option (Grid 12) := box8145_11_gram21_rightRows.map Grid.ofRows
private theorem box8145_11_gram21_right_eq : splitChild? row8145Orientation.signs box8145_11_gram20_left 0 0 4 5 (68194466482220) true = box8145_11_gram21_right := by decide +kernel

private theorem box8145_11_gram22_run : box8145_11_gram21_left.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram21_left :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram21_left

private def box8145_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram21_left 0 0 5 6 (66913239196589) false).map Grid.toRows)
private def box8145_11_gram22_left : Option (Grid 12) := box8145_11_gram22_leftRows.map Grid.ofRows
private theorem box8145_11_gram22_left_eq : splitChild? row8145Orientation.signs box8145_11_gram21_left 0 0 5 6 (66913239196589) false = box8145_11_gram22_left := by decide +kernel

private def box8145_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram21_left 0 0 5 6 (66913239196589) true).map Grid.toRows)
private def box8145_11_gram22_right : Option (Grid 12) := box8145_11_gram22_rightRows.map Grid.ofRows
private theorem box8145_11_gram22_right_eq : splitChild? row8145Orientation.signs box8145_11_gram21_left 0 0 5 6 (66913239196589) true = box8145_11_gram22_right := by decide +kernel

private def box8145_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram22_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_11_gram23_run0 : Option (Grid 12) := box8145_11_gram23_run0Rows.map Grid.ofRows
private theorem box8145_11_gram23_run0_eq : (box8145_11_gram22_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_11_gram23_run0 := by decide +kernel

private theorem box8145_11_gram23_run : box8145_11_gram22_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_11_gram23_run0 :=
  box8145_11_gram23_run0_eq

def box8145_11_gram23 : Tree 12 := .close 2 0xa652a265
private theorem box8145_11_gram23_checked : box8145_11_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram23_run (by decide +kernel)

private def box8145_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram22_right.bind (run row8145Orientation.signs 2 0xb465a265))).map Grid.toRows)
private def box8145_11_gram24_run0 : Option (Grid 12) := box8145_11_gram24_run0Rows.map Grid.ofRows
private theorem box8145_11_gram24_run0_eq : (box8145_11_gram22_right.bind (run row8145Orientation.signs 2 0xb465a265)) = box8145_11_gram24_run0 := by decide +kernel

private theorem box8145_11_gram24_run : box8145_11_gram22_right.bind (run row8145Orientation.signs 2 0xb465a265) = box8145_11_gram24_run0 :=
  box8145_11_gram24_run0_eq

private def box8145_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram24_run0 0 0 1 5 (102297059168270) false).map Grid.toRows)
private def box8145_11_gram24_left : Option (Grid 12) := box8145_11_gram24_leftRows.map Grid.ofRows
private theorem box8145_11_gram24_left_eq : splitChild? row8145Orientation.signs box8145_11_gram24_run0 0 0 1 5 (102297059168270) false = box8145_11_gram24_left := by decide +kernel

private def box8145_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram24_run0 0 0 1 5 (102297059168270) true).map Grid.toRows)
private def box8145_11_gram24_right : Option (Grid 12) := box8145_11_gram24_rightRows.map Grid.ofRows
private theorem box8145_11_gram24_right_eq : splitChild? row8145Orientation.signs box8145_11_gram24_run0 0 0 1 5 (102297059168270) true = box8145_11_gram24_right := by decide +kernel

private def box8145_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram24_left.bind (run row8145Orientation.signs 11 0x50424051504240515042405150424051a15250424051))).map Grid.toRows)
private def box8145_11_gram25_run0 : Option (Grid 12) := box8145_11_gram25_run0Rows.map Grid.ofRows
private theorem box8145_11_gram25_run0_eq : (box8145_11_gram24_left.bind (run row8145Orientation.signs 11 0x50424051504240515042405150424051a15250424051)) = box8145_11_gram25_run0 := by decide +kernel

private theorem box8145_11_gram25_run : box8145_11_gram24_left.bind (run row8145Orientation.signs 11 0x50424051504240515042405150424051a15250424051) = box8145_11_gram25_run0 :=
  box8145_11_gram25_run0_eq

private def box8145_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram25_run0 0 0 4 5 (46845218443659) false).map Grid.toRows)
private def box8145_11_gram25_left : Option (Grid 12) := box8145_11_gram25_leftRows.map Grid.ofRows
private theorem box8145_11_gram25_left_eq : splitChild? row8145Orientation.signs box8145_11_gram25_run0 0 0 4 5 (46845218443659) false = box8145_11_gram25_left := by decide +kernel

private def box8145_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram25_run0 0 0 4 5 (46845218443659) true).map Grid.toRows)
private def box8145_11_gram25_right : Option (Grid 12) := box8145_11_gram25_rightRows.map Grid.ofRows
private theorem box8145_11_gram25_right_eq : splitChild? row8145Orientation.signs box8145_11_gram25_run0 0 0 4 5 (46845218443659) true = box8145_11_gram25_right := by decide +kernel

private def box8145_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram25_left.bind (run row8145Orientation.signs 32 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5b1546054a392a15283425042a351435140518241904150419321213053104310321086b9b1a9a165b19496548654925491542154a45250424051934150414310))).map Grid.toRows)
private def box8145_11_gram26_run0 : Option (Grid 12) := box8145_11_gram26_run0Rows.map Grid.ofRows
private theorem box8145_11_gram26_run0_eq : (box8145_11_gram25_left.bind (run row8145Orientation.signs 32 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5b1546054a392a15283425042a351435140518241904150419321213053104310321086b9b1a9a165b19496548654925491542154a45250424051934150414310)) = box8145_11_gram26_run0 := by decide +kernel

private def box8145_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram26_run0.bind (run row8145Orientation.signs 32 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5))).map Grid.toRows)
private def box8145_11_gram26_run32 : Option (Grid 12) := box8145_11_gram26_run32Rows.map Grid.ofRows
private theorem box8145_11_gram26_run32_eq : (box8145_11_gram26_run0.bind (run row8145Orientation.signs 32 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5)) = box8145_11_gram26_run32 := by decide +kernel

private def box8145_11_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram26_run32.bind (run row8145Orientation.signs 32 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a05260525042803243519051405185418241))).map Grid.toRows)
private def box8145_11_gram26_run64 : Option (Grid 12) := box8145_11_gram26_run64Rows.map Grid.ofRows
private theorem box8145_11_gram26_run64_eq : (box8145_11_gram26_run32.bind (run row8145Orientation.signs 32 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a05260525042803243519051405185418241)) = box8145_11_gram26_run64 := by decide +kernel

private def box8145_11_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram26_run64.bind (run row8145Orientation.signs 14 0x40a880a5a084a0748073704343828541704181a681b582a58065a184))).map Grid.toRows)
private def box8145_11_gram26_run96 : Option (Grid 12) := box8145_11_gram26_run96Rows.map Grid.ofRows
private theorem box8145_11_gram26_run96_eq : (box8145_11_gram26_run64.bind (run row8145Orientation.signs 14 0x40a880a5a084a0748073704343828541704181a681b582a58065a184)) = box8145_11_gram26_run96 := by decide +kernel

private theorem box8145_11_gram26_run : box8145_11_gram25_left.bind (run row8145Orientation.signs 110 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5b1546054a392a15283425042a351435140518241904150419321213053104310321086b9b1a9a165b19496548654925491542154a45250424051934150414310) = box8145_11_gram26_run96 :=
  run_from_eq row8145Orientation.signs 32 78 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5b1546054a392a15283425042a351435140518241904150419321213053104310321086b9b1a9a165b19496548654925491542154a45250424051934150414310 box8145_11_gram26_run0_eq (run_from_eq row8145Orientation.signs 32 46 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5 box8145_11_gram26_run32_eq (run_from_eq row8145Orientation.signs 32 14 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a05260525042803243519051405185418241 box8145_11_gram26_run64_eq (box8145_11_gram26_run96_eq)))

def box8145_11_gram26 : Tree 12 := .close 110 0x40a880a5a084a0748073704343828541704181a681b582a58065a1848654b15471a3a43243518540a3405340713043103210b1a970a974b8b59881b5b495806586546054a043a392a152a0526052504280324351905140518541824180415041a0315340213043103210b1a9b59893b7b38781b582a5b385a184a062a15283425042a43243514051854153415340213043103210b1a9a38782a681b5b1546054a392a15283425042a351435140518241904150419321213053104310321086b9b1a9a165b19496548654925491542154a45250424051934150414310
private theorem box8145_11_gram26_checked : box8145_11_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram26_run (by decide +kernel)

private def box8145_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram25_right.bind (run row8145Orientation.signs 32 0x743272412130321072a972a5746571a3a3924382a362a15283427541634182419321632171302130321070a9a387a184218490548192a062a05283428291905160512130321082a9a4b874b8b465756492548254915421545042405193414310))).map Grid.toRows)
private def box8145_11_gram27_run0 : Option (Grid 12) := box8145_11_gram27_run0Rows.map Grid.ofRows
private theorem box8145_11_gram27_run0_eq : (box8145_11_gram25_right.bind (run row8145Orientation.signs 32 0x743272412130321072a972a5746571a3a3924382a362a15283427541634182419321632171302130321070a9a387a184218490548192a062a05283428291905160512130321082a9a4b874b8b465756492548254915421545042405193414310)) = box8145_11_gram27_run0 := by decide +kernel

private def box8145_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram27_run0.bind (run row8145Orientation.signs 16 0x743272412130321072a972a5746571a3a3924382a362a1528342754163418241))).map Grid.toRows)
private def box8145_11_gram27_run32 : Option (Grid 12) := box8145_11_gram27_run32Rows.map Grid.ofRows
private theorem box8145_11_gram27_run32_eq : (box8145_11_gram27_run0.bind (run row8145Orientation.signs 16 0x743272412130321072a972a5746571a3a3924382a362a1528342754163418241)) = box8145_11_gram27_run32 := by decide +kernel

private theorem box8145_11_gram27_run : box8145_11_gram25_right.bind (run row8145Orientation.signs 48 0x743272412130321072a972a5746571a3a3924382a362a15283427541634182419321632171302130321070a9a387a184218490548192a062a05283428291905160512130321082a9a4b874b8b465756492548254915421545042405193414310) = box8145_11_gram27_run32 :=
  run_from_eq row8145Orientation.signs 32 16 0x743272412130321072a972a5746571a3a3924382a362a15283427541634182419321632171302130321070a9a387a184218490548192a062a05283428291905160512130321082a9a4b874b8b465756492548254915421545042405193414310 box8145_11_gram27_run0_eq (box8145_11_gram27_run32_eq)

def box8145_11_gram27 : Tree 12 := .close 48 0x743272412130321072a972a5746571a3a3924382a362a15283427541634182419321632171302130321070a9a387a184218490548192a062a05283428291905160512130321082a9a4b874b8b465756492548254915421545042405193414310
private theorem box8145_11_gram27_checked : box8145_11_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram27_run (by decide +kernel)

def box8145_11_gram25 : Tree 12 := .split 11 0x50424051504240515042405150424051a15250424051 4 5 (46845218443659) box8145_11_gram26 box8145_11_gram27
private theorem box8145_11_gram25_checked : box8145_11_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram25_run box8145_11_gram25_left_eq box8145_11_gram25_right_eq box8145_11_gram26_checked box8145_11_gram27_checked

private def box8145_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram24_right.bind (run row8145Orientation.signs 13 0x2130321083b58241213053103210504240512154504240515041))).map Grid.toRows)
private def box8145_11_gram28_run0 : Option (Grid 12) := box8145_11_gram28_run0Rows.map Grid.ofRows
private theorem box8145_11_gram28_run0_eq : (box8145_11_gram24_right.bind (run row8145Orientation.signs 13 0x2130321083b58241213053103210504240512154504240515041)) = box8145_11_gram28_run0 := by decide +kernel

private theorem box8145_11_gram28_run : box8145_11_gram24_right.bind (run row8145Orientation.signs 13 0x2130321083b58241213053103210504240512154504240515041) = box8145_11_gram28_run0 :=
  box8145_11_gram28_run0_eq

private def box8145_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram28_run0 0 0 4 5 (46845218443659) false).map Grid.toRows)
private def box8145_11_gram28_left : Option (Grid 12) := box8145_11_gram28_leftRows.map Grid.ofRows
private theorem box8145_11_gram28_left_eq : splitChild? row8145Orientation.signs box8145_11_gram28_run0 0 0 4 5 (46845218443659) false = box8145_11_gram28_left := by decide +kernel

private def box8145_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram28_run0 0 0 4 5 (46845218443659) true).map Grid.toRows)
private def box8145_11_gram28_right : Option (Grid 12) := box8145_11_gram28_rightRows.map Grid.ofRows
private theorem box8145_11_gram28_right_eq : splitChild? row8145Orientation.signs box8145_11_gram28_run0 0 0 4 5 (46845218443659) true = box8145_11_gram28_right := by decide +kernel

private def box8145_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram28_left.bind (run row8145Orientation.signs 5 0x54104052504240515041))).map Grid.toRows)
private def box8145_11_gram29_run0 : Option (Grid 12) := box8145_11_gram29_run0Rows.map Grid.ofRows
private theorem box8145_11_gram29_run0_eq : (box8145_11_gram28_left.bind (run row8145Orientation.signs 5 0x54104052504240515041)) = box8145_11_gram29_run0 := by decide +kernel

private theorem box8145_11_gram29_run : box8145_11_gram28_left.bind (run row8145Orientation.signs 5 0x54104052504240515041) = box8145_11_gram29_run0 :=
  box8145_11_gram29_run0_eq

def box8145_11_gram29 : Tree 12 := .close 5 0x54104052504240515041
private theorem box8145_11_gram29_checked : box8145_11_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram29_run (by decide +kernel)

private def box8145_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram28_right.bind (run row8145Orientation.signs 17 0xa97393a2a392938293212130a320321082a9a387925491542154a052834293414310))).map Grid.toRows)
private def box8145_11_gram30_run0 : Option (Grid 12) := box8145_11_gram30_run0Rows.map Grid.ofRows
private theorem box8145_11_gram30_run0_eq : (box8145_11_gram28_right.bind (run row8145Orientation.signs 17 0xa97393a2a392938293212130a320321082a9a387925491542154a052834293414310)) = box8145_11_gram30_run0 := by decide +kernel

private theorem box8145_11_gram30_run : box8145_11_gram28_right.bind (run row8145Orientation.signs 17 0xa97393a2a392938293212130a320321082a9a387925491542154a052834293414310) = box8145_11_gram30_run0 :=
  box8145_11_gram30_run0_eq

def box8145_11_gram30 : Tree 12 := .close 17 0xa97393a2a392938293212130a320321082a9a387925491542154a052834293414310
private theorem box8145_11_gram30_checked : box8145_11_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram30_run (by decide +kernel)

def box8145_11_gram28 : Tree 12 := .split 13 0x2130321083b58241213053103210504240512154504240515041 4 5 (46845218443659) box8145_11_gram29 box8145_11_gram30
private theorem box8145_11_gram28_checked : box8145_11_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram28_run box8145_11_gram28_left_eq box8145_11_gram28_right_eq box8145_11_gram29_checked box8145_11_gram30_checked

def box8145_11_gram24 : Tree 12 := .split 2 0xb465a265 1 5 (102297059168270) box8145_11_gram25 box8145_11_gram28
private theorem box8145_11_gram24_checked : box8145_11_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram24_run box8145_11_gram24_left_eq box8145_11_gram24_right_eq box8145_11_gram25_checked box8145_11_gram28_checked

def box8145_11_gram22 : Tree 12 := .split 0 0x0 5 6 (66913239196589) box8145_11_gram23 box8145_11_gram24
private theorem box8145_11_gram22_checked : box8145_11_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram22_run box8145_11_gram22_left_eq box8145_11_gram22_right_eq box8145_11_gram23_checked box8145_11_gram24_checked

private def box8145_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram21_right.bind (run row8145Orientation.signs 4 0x925482549154a452))).map Grid.toRows)
private def box8145_11_gram31_run0 : Option (Grid 12) := box8145_11_gram31_run0Rows.map Grid.ofRows
private theorem box8145_11_gram31_run0_eq : (box8145_11_gram21_right.bind (run row8145Orientation.signs 4 0x925482549154a452)) = box8145_11_gram31_run0 := by decide +kernel

private theorem box8145_11_gram31_run : box8145_11_gram21_right.bind (run row8145Orientation.signs 4 0x925482549154a452) = box8145_11_gram31_run0 :=
  box8145_11_gram31_run0_eq

private def box8145_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram31_run0 0 0 5 6 (66913239196589) false).map Grid.toRows)
private def box8145_11_gram31_left : Option (Grid 12) := box8145_11_gram31_leftRows.map Grid.ofRows
private theorem box8145_11_gram31_left_eq : splitChild? row8145Orientation.signs box8145_11_gram31_run0 0 0 5 6 (66913239196589) false = box8145_11_gram31_left := by decide +kernel

private def box8145_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram31_run0 0 0 5 6 (66913239196589) true).map Grid.toRows)
private def box8145_11_gram31_right : Option (Grid 12) := box8145_11_gram31_rightRows.map Grid.ofRows
private theorem box8145_11_gram31_right_eq : splitChild? row8145Orientation.signs box8145_11_gram31_run0 0 0 5 6 (66913239196589) true = box8145_11_gram31_right := by decide +kernel

private def box8145_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram31_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_11_gram32_run0 : Option (Grid 12) := box8145_11_gram32_run0Rows.map Grid.ofRows
private theorem box8145_11_gram32_run0_eq : (box8145_11_gram31_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_11_gram32_run0 := by decide +kernel

private theorem box8145_11_gram32_run : box8145_11_gram31_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_11_gram32_run0 :=
  box8145_11_gram32_run0_eq

def box8145_11_gram32 : Tree 12 := .close 2 0xa652a265
private theorem box8145_11_gram32_checked : box8145_11_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram32_run (by decide +kernel)

private def box8145_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram31_right.bind (run row8145Orientation.signs 15 0x21a6a192a1848192a15282a972a9a4b874b882a672a5b465a26575648654))).map Grid.toRows)
private def box8145_11_gram33_run0 : Option (Grid 12) := box8145_11_gram33_run0Rows.map Grid.ofRows
private theorem box8145_11_gram33_run0_eq : (box8145_11_gram31_right.bind (run row8145Orientation.signs 15 0x21a6a192a1848192a15282a972a9a4b874b882a672a5b465a26575648654)) = box8145_11_gram33_run0 := by decide +kernel

private theorem box8145_11_gram33_run : box8145_11_gram31_right.bind (run row8145Orientation.signs 15 0x21a6a192a1848192a15282a972a9a4b874b882a672a5b465a26575648654) = box8145_11_gram33_run0 :=
  box8145_11_gram33_run0_eq

private def box8145_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram33_run0 0 0 1 5 (102297059168270) false).map Grid.toRows)
private def box8145_11_gram33_left : Option (Grid 12) := box8145_11_gram33_leftRows.map Grid.ofRows
private theorem box8145_11_gram33_left_eq : splitChild? row8145Orientation.signs box8145_11_gram33_run0 0 0 1 5 (102297059168270) false = box8145_11_gram33_left := by decide +kernel

private def box8145_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram33_run0 0 0 1 5 (102297059168270) true).map Grid.toRows)
private def box8145_11_gram33_right : Option (Grid 12) := box8145_11_gram33_rightRows.map Grid.ofRows
private theorem box8145_11_gram33_right_eq : splitChild? row8145Orientation.signs box8145_11_gram33_run0 0 0 1 5 (102297059168270) true = box8145_11_gram33_right := by decide +kernel

private def box8145_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram33_left.bind (run row8145Orientation.signs 15 0x21737230321071a9a184218470312130321071a981a6a16521659154a152))).map Grid.toRows)
private def box8145_11_gram34_run0 : Option (Grid 12) := box8145_11_gram34_run0Rows.map Grid.ofRows
private theorem box8145_11_gram34_run0_eq : (box8145_11_gram33_left.bind (run row8145Orientation.signs 15 0x21737230321071a9a184218470312130321071a981a6a16521659154a152)) = box8145_11_gram34_run0 := by decide +kernel

private theorem box8145_11_gram34_run : box8145_11_gram33_left.bind (run row8145Orientation.signs 15 0x21737230321071a9a184218470312130321071a981a6a16521659154a152) = box8145_11_gram34_run0 :=
  box8145_11_gram34_run0_eq

def box8145_11_gram34 : Tree 12 := .close 15 0x21737230321071a9a184218470312130321071a981a6a16521659154a152
private theorem box8145_11_gram34_checked : box8145_11_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram34_run (by decide +kernel)

private def box8145_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram33_right.bind (run row8145Orientation.signs 13 0x2130321021848192213032102130321043102165915440515341))).map Grid.toRows)
private def box8145_11_gram35_run0 : Option (Grid 12) := box8145_11_gram35_run0Rows.map Grid.ofRows
private theorem box8145_11_gram35_run0_eq : (box8145_11_gram33_right.bind (run row8145Orientation.signs 13 0x2130321021848192213032102130321043102165915440515341)) = box8145_11_gram35_run0 := by decide +kernel

private theorem box8145_11_gram35_run : box8145_11_gram33_right.bind (run row8145Orientation.signs 13 0x2130321021848192213032102130321043102165915440515341) = box8145_11_gram35_run0 :=
  box8145_11_gram35_run0_eq

private def box8145_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram35_run0 0 0 4 5 (89543714520781) false).map Grid.toRows)
private def box8145_11_gram35_left : Option (Grid 12) := box8145_11_gram35_leftRows.map Grid.ofRows
private theorem box8145_11_gram35_left_eq : splitChild? row8145Orientation.signs box8145_11_gram35_run0 0 0 4 5 (89543714520781) false = box8145_11_gram35_left := by decide +kernel

private def box8145_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram35_run0 0 0 4 5 (89543714520781) true).map Grid.toRows)
private def box8145_11_gram35_right : Option (Grid 12) := box8145_11_gram35_rightRows.map Grid.ofRows
private theorem box8145_11_gram35_right_eq : splitChild? row8145Orientation.signs box8145_11_gram35_run0 0 0 4 5 (89543714520781) true = box8145_11_gram35_right := by decide +kernel

private def box8145_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram35_left.bind (run row8145Orientation.signs 25 0x2073724370434382834270314310321071a982a6a1842184a19281928291405186b982a99654865492549154504240515041))).map Grid.toRows)
private def box8145_11_gram36_run0 : Option (Grid 12) := box8145_11_gram36_run0Rows.map Grid.ofRows
private theorem box8145_11_gram36_run0_eq : (box8145_11_gram35_left.bind (run row8145Orientation.signs 25 0x2073724370434382834270314310321071a982a6a1842184a19281928291405186b982a99654865492549154504240515041)) = box8145_11_gram36_run0 := by decide +kernel

private theorem box8145_11_gram36_run : box8145_11_gram35_left.bind (run row8145Orientation.signs 25 0x2073724370434382834270314310321071a982a6a1842184a19281928291405186b982a99654865492549154504240515041) = box8145_11_gram36_run0 :=
  box8145_11_gram36_run0_eq

def box8145_11_gram36 : Tree 12 := .close 25 0x2073724370434382834270314310321071a982a6a1842184a19281928291405186b982a99654865492549154504240515041
private theorem box8145_11_gram36_checked : box8145_11_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram36_run (by decide +kernel)

private def box8145_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram35_right.bind (run row8145Orientation.signs 32 0x7043437274327032435172312130321072a971a9a9b8a7b897b874b87298538742a621a6b465a184b86475648654925482549154a192a452615285428342432121303210))).map Grid.toRows)
private def box8145_11_gram37_run0 : Option (Grid 12) := box8145_11_gram37_run0Rows.map Grid.ofRows
private theorem box8145_11_gram37_run0_eq : (box8145_11_gram35_right.bind (run row8145Orientation.signs 32 0x7043437274327032435172312130321072a971a9a9b8a7b897b874b87298538742a621a6b465a184b86475648654925482549154a192a452615285428342432121303210)) = box8145_11_gram37_run0 := by decide +kernel

private def box8145_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram37_run0.bind (run row8145Orientation.signs 2 0x70434372))).map Grid.toRows)
private def box8145_11_gram37_run32 : Option (Grid 12) := box8145_11_gram37_run32Rows.map Grid.ofRows
private theorem box8145_11_gram37_run32_eq : (box8145_11_gram37_run0.bind (run row8145Orientation.signs 2 0x70434372)) = box8145_11_gram37_run32 := by decide +kernel

private theorem box8145_11_gram37_run : box8145_11_gram35_right.bind (run row8145Orientation.signs 34 0x7043437274327032435172312130321072a971a9a9b8a7b897b874b87298538742a621a6b465a184b86475648654925482549154a192a452615285428342432121303210) = box8145_11_gram37_run32 :=
  run_from_eq row8145Orientation.signs 32 2 0x7043437274327032435172312130321072a971a9a9b8a7b897b874b87298538742a621a6b465a184b86475648654925482549154a192a452615285428342432121303210 box8145_11_gram37_run0_eq (box8145_11_gram37_run32_eq)

def box8145_11_gram37 : Tree 12 := .close 34 0x7043437274327032435172312130321072a971a9a9b8a7b897b874b87298538742a621a6b465a184b86475648654925482549154a192a452615285428342432121303210
private theorem box8145_11_gram37_checked : box8145_11_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram37_run (by decide +kernel)

def box8145_11_gram35 : Tree 12 := .split 13 0x2130321021848192213032102130321043102165915440515341 4 5 (89543714520781) box8145_11_gram36 box8145_11_gram37
private theorem box8145_11_gram35_checked : box8145_11_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram35_run box8145_11_gram35_left_eq box8145_11_gram35_right_eq box8145_11_gram36_checked box8145_11_gram37_checked

def box8145_11_gram33 : Tree 12 := .split 15 0x21a6a192a1848192a15282a972a9a4b874b882a672a5b465a26575648654 1 5 (102297059168270) box8145_11_gram34 box8145_11_gram35
private theorem box8145_11_gram33_checked : box8145_11_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram33_run box8145_11_gram33_left_eq box8145_11_gram33_right_eq box8145_11_gram34_checked box8145_11_gram35_checked

def box8145_11_gram31 : Tree 12 := .split 4 0x925482549154a452 5 6 (66913239196589) box8145_11_gram32 box8145_11_gram33
private theorem box8145_11_gram31_checked : box8145_11_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram21_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram31_run box8145_11_gram31_left_eq box8145_11_gram31_right_eq box8145_11_gram32_checked box8145_11_gram33_checked

def box8145_11_gram21 : Tree 12 := .split 0 0x0 4 5 (68194466482220) box8145_11_gram22 box8145_11_gram31
private theorem box8145_11_gram21_checked : box8145_11_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram21_run box8145_11_gram21_left_eq box8145_11_gram21_right_eq box8145_11_gram22_checked box8145_11_gram31_checked

private def box8145_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram20_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_11_gram38_run0 : Option (Grid 12) := box8145_11_gram38_run0Rows.map Grid.ofRows
private theorem box8145_11_gram38_run0_eq : (box8145_11_gram20_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_11_gram38_run0 := by decide +kernel

private theorem box8145_11_gram38_run : box8145_11_gram20_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_11_gram38_run0 :=
  box8145_11_gram38_run0_eq

private def box8145_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram38_run0 0 0 4 5 (68194466482220) false).map Grid.toRows)
private def box8145_11_gram38_left : Option (Grid 12) := box8145_11_gram38_leftRows.map Grid.ofRows
private theorem box8145_11_gram38_left_eq : splitChild? row8145Orientation.signs box8145_11_gram38_run0 0 0 4 5 (68194466482220) false = box8145_11_gram38_left := by decide +kernel

private def box8145_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram38_run0 0 0 4 5 (68194466482220) true).map Grid.toRows)
private def box8145_11_gram38_right : Option (Grid 12) := box8145_11_gram38_rightRows.map Grid.ofRows
private theorem box8145_11_gram38_right_eq : splitChild? row8145Orientation.signs box8145_11_gram38_run0 0 0 4 5 (68194466482220) true = box8145_11_gram38_right := by decide +kernel

private def box8145_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram38_left.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_11_gram39_run0 : Option (Grid 12) := box8145_11_gram39_run0Rows.map Grid.ofRows
private theorem box8145_11_gram39_run0_eq : (box8145_11_gram38_left.bind (run row8145Orientation.signs 1 0x5041)) = box8145_11_gram39_run0 := by decide +kernel

private theorem box8145_11_gram39_run : box8145_11_gram38_left.bind (run row8145Orientation.signs 1 0x5041) = box8145_11_gram39_run0 :=
  box8145_11_gram39_run0_eq

private def box8145_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram39_run0 0 0 5 6 (66913239196589) false).map Grid.toRows)
private def box8145_11_gram39_left : Option (Grid 12) := box8145_11_gram39_leftRows.map Grid.ofRows
private theorem box8145_11_gram39_left_eq : splitChild? row8145Orientation.signs box8145_11_gram39_run0 0 0 5 6 (66913239196589) false = box8145_11_gram39_left := by decide +kernel

private def box8145_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram39_run0 0 0 5 6 (66913239196589) true).map Grid.toRows)
private def box8145_11_gram39_right : Option (Grid 12) := box8145_11_gram39_rightRows.map Grid.ofRows
private theorem box8145_11_gram39_right_eq : splitChild? row8145Orientation.signs box8145_11_gram39_run0 0 0 5 6 (66913239196589) true = box8145_11_gram39_right := by decide +kernel

private def box8145_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram39_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_11_gram40_run0 : Option (Grid 12) := box8145_11_gram40_run0Rows.map Grid.ofRows
private theorem box8145_11_gram40_run0_eq : (box8145_11_gram39_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_11_gram40_run0 := by decide +kernel

private theorem box8145_11_gram40_run : box8145_11_gram39_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_11_gram40_run0 :=
  box8145_11_gram40_run0_eq

def box8145_11_gram40 : Tree 12 := .close 2 0xa652a265
private theorem box8145_11_gram40_checked : box8145_11_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram40_run (by decide +kernel)

private theorem box8145_11_gram41_run : box8145_11_gram39_right.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram39_right :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram39_right

private def box8145_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram39_right 0 0 1 5 (172913095737228) false).map Grid.toRows)
private def box8145_11_gram41_left : Option (Grid 12) := box8145_11_gram41_leftRows.map Grid.ofRows
private theorem box8145_11_gram41_left_eq : splitChild? row8145Orientation.signs box8145_11_gram39_right 0 0 1 5 (172913095737228) false = box8145_11_gram41_left := by decide +kernel

private def box8145_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram39_right 0 0 1 5 (172913095737228) true).map Grid.toRows)
private def box8145_11_gram41_right : Option (Grid 12) := box8145_11_gram41_rightRows.map Grid.ofRows
private theorem box8145_11_gram41_right_eq : splitChild? row8145Orientation.signs box8145_11_gram39_right 0 0 1 5 (172913095737228) true = box8145_11_gram41_right := by decide +kernel

private def box8145_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram41_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051))).map Grid.toRows)
private def box8145_11_gram42_run0 : Option (Grid 12) := box8145_11_gram42_run0Rows.map Grid.ofRows
private theorem box8145_11_gram42_run0_eq : (box8145_11_gram41_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051)) = box8145_11_gram42_run0 := by decide +kernel

private theorem box8145_11_gram42_run : box8145_11_gram41_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051) = box8145_11_gram42_run0 :=
  box8145_11_gram42_run0_eq

def box8145_11_gram42 : Tree 12 := .close 7 0x5410405250424051504150424051
private theorem box8145_11_gram42_checked : box8145_11_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram42_run (by decide +kernel)

private def box8145_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram41_right.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_11_gram43_run0 : Option (Grid 12) := box8145_11_gram43_run0Rows.map Grid.ofRows
private theorem box8145_11_gram43_run0_eq : (box8145_11_gram41_right.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_11_gram43_run0 := by decide +kernel

private theorem box8145_11_gram43_run : box8145_11_gram41_right.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_11_gram43_run0 :=
  box8145_11_gram43_run0_eq

def box8145_11_gram43 : Tree 12 := .close 3 0x541040525041
private theorem box8145_11_gram43_checked : box8145_11_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram43_run (by decide +kernel)

def box8145_11_gram41 : Tree 12 := .split 0 0x0 1 5 (172913095737228) box8145_11_gram42 box8145_11_gram43
private theorem box8145_11_gram41_checked : box8145_11_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram39_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram41_run box8145_11_gram41_left_eq box8145_11_gram41_right_eq box8145_11_gram42_checked box8145_11_gram43_checked

def box8145_11_gram39 : Tree 12 := .split 1 0x5041 5 6 (66913239196589) box8145_11_gram40 box8145_11_gram41
private theorem box8145_11_gram39_checked : box8145_11_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram39_run box8145_11_gram39_left_eq box8145_11_gram39_right_eq box8145_11_gram40_checked box8145_11_gram41_checked

private def box8145_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram38_right.bind (run row8145Orientation.signs 1 0x8254))).map Grid.toRows)
private def box8145_11_gram44_run0 : Option (Grid 12) := box8145_11_gram44_run0Rows.map Grid.ofRows
private theorem box8145_11_gram44_run0_eq : (box8145_11_gram38_right.bind (run row8145Orientation.signs 1 0x8254)) = box8145_11_gram44_run0 := by decide +kernel

private theorem box8145_11_gram44_run : box8145_11_gram38_right.bind (run row8145Orientation.signs 1 0x8254) = box8145_11_gram44_run0 :=
  box8145_11_gram44_run0_eq

private def box8145_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram44_run0 0 0 5 6 (66913239196589) false).map Grid.toRows)
private def box8145_11_gram44_left : Option (Grid 12) := box8145_11_gram44_leftRows.map Grid.ofRows
private theorem box8145_11_gram44_left_eq : splitChild? row8145Orientation.signs box8145_11_gram44_run0 0 0 5 6 (66913239196589) false = box8145_11_gram44_left := by decide +kernel

private def box8145_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram44_run0 0 0 5 6 (66913239196589) true).map Grid.toRows)
private def box8145_11_gram44_right : Option (Grid 12) := box8145_11_gram44_rightRows.map Grid.ofRows
private theorem box8145_11_gram44_right_eq : splitChild? row8145Orientation.signs box8145_11_gram44_run0 0 0 5 6 (66913239196589) true = box8145_11_gram44_right := by decide +kernel

private def box8145_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram44_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_11_gram45_run0 : Option (Grid 12) := box8145_11_gram45_run0Rows.map Grid.ofRows
private theorem box8145_11_gram45_run0_eq : (box8145_11_gram44_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_11_gram45_run0 := by decide +kernel

private theorem box8145_11_gram45_run : box8145_11_gram44_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_11_gram45_run0 :=
  box8145_11_gram45_run0_eq

def box8145_11_gram45 : Tree 12 := .close 2 0xa652a265
private theorem box8145_11_gram45_checked : box8145_11_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram45_run (by decide +kernel)

private def box8145_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram44_right.bind (run row8145Orientation.signs 9 0x86b996b8a4b874b872a5b465756496548654))).map Grid.toRows)
private def box8145_11_gram46_run0 : Option (Grid 12) := box8145_11_gram46_run0Rows.map Grid.ofRows
private theorem box8145_11_gram46_run0_eq : (box8145_11_gram44_right.bind (run row8145Orientation.signs 9 0x86b996b8a4b874b872a5b465756496548654)) = box8145_11_gram46_run0 := by decide +kernel

private theorem box8145_11_gram46_run : box8145_11_gram44_right.bind (run row8145Orientation.signs 9 0x86b996b8a4b874b872a5b465756496548654) = box8145_11_gram46_run0 :=
  box8145_11_gram46_run0_eq

private def box8145_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram46_run0 0 0 1 5 (172913095737228) false).map Grid.toRows)
private def box8145_11_gram46_left : Option (Grid 12) := box8145_11_gram46_leftRows.map Grid.ofRows
private theorem box8145_11_gram46_left_eq : splitChild? row8145Orientation.signs box8145_11_gram46_run0 0 0 1 5 (172913095737228) false = box8145_11_gram46_left := by decide +kernel

private def box8145_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram46_run0 0 0 1 5 (172913095737228) true).map Grid.toRows)
private def box8145_11_gram46_right : Option (Grid 12) := box8145_11_gram46_rightRows.map Grid.ofRows
private theorem box8145_11_gram46_right_eq : splitChild? row8145Orientation.signs box8145_11_gram46_run0 0 0 1 5 (172913095737228) true = box8145_11_gram46_right := by decide +kernel

private def box8145_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram46_left.bind (run row8145Orientation.signs 4 0x9341214043104051))).map Grid.toRows)
private def box8145_11_gram47_run0 : Option (Grid 12) := box8145_11_gram47_run0Rows.map Grid.ofRows
private theorem box8145_11_gram47_run0_eq : (box8145_11_gram46_left.bind (run row8145Orientation.signs 4 0x9341214043104051)) = box8145_11_gram47_run0 := by decide +kernel

private theorem box8145_11_gram47_run : box8145_11_gram46_left.bind (run row8145Orientation.signs 4 0x9341214043104051) = box8145_11_gram47_run0 :=
  box8145_11_gram47_run0_eq

private def box8145_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram47_run0 0 0 4 5 (89543714520781) false).map Grid.toRows)
private def box8145_11_gram47_left : Option (Grid 12) := box8145_11_gram47_leftRows.map Grid.ofRows
private theorem box8145_11_gram47_left_eq : splitChild? row8145Orientation.signs box8145_11_gram47_run0 0 0 4 5 (89543714520781) false = box8145_11_gram47_left := by decide +kernel

private def box8145_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram47_run0 0 0 4 5 (89543714520781) true).map Grid.toRows)
private def box8145_11_gram47_right : Option (Grid 12) := box8145_11_gram47_rightRows.map Grid.ofRows
private theorem box8145_11_gram47_right_eq : splitChild? row8145Orientation.signs box8145_11_gram47_run0 0 0 4 5 (89543714520781) true = box8145_11_gram47_right := by decide +kernel

private def box8145_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram47_left.bind (run row8145Orientation.signs 24 0x74324361724171302130631070a990546352a05250429051405163205310321072a99254915421546052504240515041))).map Grid.toRows)
private def box8145_11_gram48_run0 : Option (Grid 12) := box8145_11_gram48_run0Rows.map Grid.ofRows
private theorem box8145_11_gram48_run0_eq : (box8145_11_gram47_left.bind (run row8145Orientation.signs 24 0x74324361724171302130631070a990546352a05250429051405163205310321072a99254915421546052504240515041)) = box8145_11_gram48_run0 := by decide +kernel

private theorem box8145_11_gram48_run : box8145_11_gram47_left.bind (run row8145Orientation.signs 24 0x74324361724171302130631070a990546352a05250429051405163205310321072a99254915421546052504240515041) = box8145_11_gram48_run0 :=
  box8145_11_gram48_run0_eq

def box8145_11_gram48 : Tree 12 := .close 24 0x74324361724171302130631070a990546352a05250429051405163205310321072a99254915421546052504240515041
private theorem box8145_11_gram48_checked : box8145_11_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram47_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram48_run (by decide +kernel)

private def box8145_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram47_right.bind (run row8145Orientation.signs 32 0x31203298938782a621a6a184618498649254a1928192a1528342932121304310321086b997b896b8a4b882a642a62195b465b86498649654865492549154a4524051))).map Grid.toRows)
private def box8145_11_gram49_run0 : Option (Grid 12) := box8145_11_gram49_run0Rows.map Grid.ofRows
private theorem box8145_11_gram49_run0_eq : (box8145_11_gram47_right.bind (run row8145Orientation.signs 32 0x31203298938782a621a6a184618498649254a1928192a1528342932121304310321086b997b896b8a4b882a642a62195b465b86498649654865492549154a4524051)) = box8145_11_gram49_run0 := by decide +kernel

private def box8145_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram49_run0.bind (run row8145Orientation.signs 1 0x3120))).map Grid.toRows)
private def box8145_11_gram49_run32 : Option (Grid 12) := box8145_11_gram49_run32Rows.map Grid.ofRows
private theorem box8145_11_gram49_run32_eq : (box8145_11_gram49_run0.bind (run row8145Orientation.signs 1 0x3120)) = box8145_11_gram49_run32 := by decide +kernel

private theorem box8145_11_gram49_run : box8145_11_gram47_right.bind (run row8145Orientation.signs 33 0x31203298938782a621a6a184618498649254a1928192a1528342932121304310321086b997b896b8a4b882a642a62195b465b86498649654865492549154a4524051) = box8145_11_gram49_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x31203298938782a621a6a184618498649254a1928192a1528342932121304310321086b997b896b8a4b882a642a62195b465b86498649654865492549154a4524051 box8145_11_gram49_run0_eq (box8145_11_gram49_run32_eq)

def box8145_11_gram49 : Tree 12 := .close 33 0x31203298938782a621a6a184618498649254a1928192a1528342932121304310321086b997b896b8a4b882a642a62195b465b86498649654865492549154a4524051
private theorem box8145_11_gram49_checked : box8145_11_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram47_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram49_run (by decide +kernel)

def box8145_11_gram47 : Tree 12 := .split 4 0x9341214043104051 4 5 (89543714520781) box8145_11_gram48 box8145_11_gram49
private theorem box8145_11_gram47_checked : box8145_11_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram47_run box8145_11_gram47_left_eq box8145_11_gram47_right_eq box8145_11_gram48_checked box8145_11_gram49_checked

private def box8145_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram46_right.bind (run row8145Orientation.signs 21 0x316061306384834243616310431083766352632053103210605250412130321040515041213032102195))).map Grid.toRows)
private def box8145_11_gram50_run0 : Option (Grid 12) := box8145_11_gram50_run0Rows.map Grid.ofRows
private theorem box8145_11_gram50_run0_eq : (box8145_11_gram46_right.bind (run row8145Orientation.signs 21 0x316061306384834243616310431083766352632053103210605250412130321040515041213032102195)) = box8145_11_gram50_run0 := by decide +kernel

private theorem box8145_11_gram50_run : box8145_11_gram46_right.bind (run row8145Orientation.signs 21 0x316061306384834243616310431083766352632053103210605250412130321040515041213032102195) = box8145_11_gram50_run0 :=
  box8145_11_gram50_run0_eq

def box8145_11_gram50 : Tree 12 := .close 21 0x316061306384834243616310431083766352632053103210605250412130321040515041213032102195
private theorem box8145_11_gram50_checked : box8145_11_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram50_run (by decide +kernel)

def box8145_11_gram46 : Tree 12 := .split 9 0x86b996b8a4b874b872a5b465756496548654 1 5 (172913095737228) box8145_11_gram47 box8145_11_gram50
private theorem box8145_11_gram46_checked : box8145_11_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram46_run box8145_11_gram46_left_eq box8145_11_gram46_right_eq box8145_11_gram47_checked box8145_11_gram50_checked

def box8145_11_gram44 : Tree 12 := .split 1 0x8254 5 6 (66913239196589) box8145_11_gram45 box8145_11_gram46
private theorem box8145_11_gram44_checked : box8145_11_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram44_run box8145_11_gram44_left_eq box8145_11_gram44_right_eq box8145_11_gram45_checked box8145_11_gram46_checked

def box8145_11_gram38 : Tree 12 := .split 1 0x5041 4 5 (68194466482220) box8145_11_gram39 box8145_11_gram44
private theorem box8145_11_gram38_checked : box8145_11_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram38_run box8145_11_gram38_left_eq box8145_11_gram38_right_eq box8145_11_gram39_checked box8145_11_gram44_checked

def box8145_11_gram20 : Tree 12 := .split 2 0x82a5a265 1 5 (137605077452749) box8145_11_gram21 box8145_11_gram38
private theorem box8145_11_gram20_checked : box8145_11_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram20_run box8145_11_gram20_left_eq box8145_11_gram20_right_eq box8145_11_gram21_checked box8145_11_gram38_checked

private def box8145_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram19_right.bind (run row8145Orientation.signs 5 0x96b8a4b8b46586545062))).map Grid.toRows)
private def box8145_11_gram51_run0 : Option (Grid 12) := box8145_11_gram51_run0Rows.map Grid.ofRows
private theorem box8145_11_gram51_run0_eq : (box8145_11_gram19_right.bind (run row8145Orientation.signs 5 0x96b8a4b8b46586545062)) = box8145_11_gram51_run0 := by decide +kernel

private theorem box8145_11_gram51_run : box8145_11_gram19_right.bind (run row8145Orientation.signs 5 0x96b8a4b8b46586545062) = box8145_11_gram51_run0 :=
  box8145_11_gram51_run0_eq

private def box8145_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram51_run0 0 0 1 5 (137605077452749) false).map Grid.toRows)
private def box8145_11_gram51_left : Option (Grid 12) := box8145_11_gram51_leftRows.map Grid.ofRows
private theorem box8145_11_gram51_left_eq : splitChild? row8145Orientation.signs box8145_11_gram51_run0 0 0 1 5 (137605077452749) false = box8145_11_gram51_left := by decide +kernel

private def box8145_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram51_run0 0 0 1 5 (137605077452749) true).map Grid.toRows)
private def box8145_11_gram51_right : Option (Grid 12) := box8145_11_gram51_rightRows.map Grid.ofRows
private theorem box8145_11_gram51_right_eq : splitChild? row8145Orientation.signs box8145_11_gram51_run0 0 0 1 5 (137605077452749) true = box8145_11_gram51_right := by decide +kernel

private theorem box8145_11_gram52_run : box8145_11_gram51_left.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram51_left :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram51_left

private def box8145_11_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram51_left 0 0 5 6 (149747776779571) false).map Grid.toRows)
private def box8145_11_gram52_left : Option (Grid 12) := box8145_11_gram52_leftRows.map Grid.ofRows
private theorem box8145_11_gram52_left_eq : splitChild? row8145Orientation.signs box8145_11_gram51_left 0 0 5 6 (149747776779571) false = box8145_11_gram52_left := by decide +kernel

private def box8145_11_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram51_left 0 0 5 6 (149747776779571) true).map Grid.toRows)
private def box8145_11_gram52_right : Option (Grid 12) := box8145_11_gram52_rightRows.map Grid.ofRows
private theorem box8145_11_gram52_right_eq : splitChild? row8145Orientation.signs box8145_11_gram51_left 0 0 5 6 (149747776779571) true = box8145_11_gram52_right := by decide +kernel

private def box8145_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram52_left.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_11_gram53_run0 : Option (Grid 12) := box8145_11_gram53_run0Rows.map Grid.ofRows
private theorem box8145_11_gram53_run0_eq : (box8145_11_gram52_left.bind (run row8145Orientation.signs 1 0xa265)) = box8145_11_gram53_run0 := by decide +kernel

private theorem box8145_11_gram53_run : box8145_11_gram52_left.bind (run row8145Orientation.signs 1 0xa265) = box8145_11_gram53_run0 :=
  box8145_11_gram53_run0_eq

private def box8145_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram53_run0 0 0 4 5 (62210334500095) false).map Grid.toRows)
private def box8145_11_gram53_left : Option (Grid 12) := box8145_11_gram53_leftRows.map Grid.ofRows
private theorem box8145_11_gram53_left_eq : splitChild? row8145Orientation.signs box8145_11_gram53_run0 0 0 4 5 (62210334500095) false = box8145_11_gram53_left := by decide +kernel

private def box8145_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram53_run0 0 0 4 5 (62210334500095) true).map Grid.toRows)
private def box8145_11_gram53_right : Option (Grid 12) := box8145_11_gram53_rightRows.map Grid.ofRows
private theorem box8145_11_gram53_right_eq : splitChild? row8145Orientation.signs box8145_11_gram53_run0 0 0 4 5 (62210334500095) true = box8145_11_gram53_right := by decide +kernel

private def box8145_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram53_left.bind (run row8145Orientation.signs 16 0x213032102130321021303210a1842130321085a6819686b996b8965486542154))).map Grid.toRows)
private def box8145_11_gram54_run0 : Option (Grid 12) := box8145_11_gram54_run0Rows.map Grid.ofRows
private theorem box8145_11_gram54_run0_eq : (box8145_11_gram53_left.bind (run row8145Orientation.signs 16 0x213032102130321021303210a1842130321085a6819686b996b8965486542154)) = box8145_11_gram54_run0 := by decide +kernel

private theorem box8145_11_gram54_run : box8145_11_gram53_left.bind (run row8145Orientation.signs 16 0x213032102130321021303210a1842130321085a6819686b996b8965486542154) = box8145_11_gram54_run0 :=
  box8145_11_gram54_run0_eq

private def box8145_11_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram54_run0 0 0 1 5 (102297059168270) false).map Grid.toRows)
private def box8145_11_gram54_left : Option (Grid 12) := box8145_11_gram54_leftRows.map Grid.ofRows
private theorem box8145_11_gram54_left_eq : splitChild? row8145Orientation.signs box8145_11_gram54_run0 0 0 1 5 (102297059168270) false = box8145_11_gram54_left := by decide +kernel

private def box8145_11_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram54_run0 0 0 1 5 (102297059168270) true).map Grid.toRows)
private def box8145_11_gram54_right : Option (Grid 12) := box8145_11_gram54_rightRows.map Grid.ofRows
private theorem box8145_11_gram54_right_eq : splitChild? row8145Orientation.signs box8145_11_gram54_run0 0 0 1 5 (102297059168270) true = box8145_11_gram54_right := by decide +kernel

private def box8145_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram54_left.bind (run row8145Orientation.signs 12 0xa165a18481648654615285412130321081a621a6a165a152))).map Grid.toRows)
private def box8145_11_gram55_run0 : Option (Grid 12) := box8145_11_gram55_run0Rows.map Grid.ofRows
private theorem box8145_11_gram55_run0_eq : (box8145_11_gram54_left.bind (run row8145Orientation.signs 12 0xa165a18481648654615285412130321081a621a6a165a152)) = box8145_11_gram55_run0 := by decide +kernel

private theorem box8145_11_gram55_run : box8145_11_gram54_left.bind (run row8145Orientation.signs 12 0xa165a18481648654615285412130321081a621a6a165a152) = box8145_11_gram55_run0 :=
  box8145_11_gram55_run0_eq

def box8145_11_gram55 : Tree 12 := .close 12 0xa165a18481648654615285412130321081a621a6a165a152
private theorem box8145_11_gram55_checked : box8145_11_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram54_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram55_run (by decide +kernel)

private def box8145_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram54_right.bind (run row8145Orientation.signs 16 0xb1855194b184b1649164816451626152b56121303210b1949164915421546152))).map Grid.toRows)
private def box8145_11_gram56_run0 : Option (Grid 12) := box8145_11_gram56_run0Rows.map Grid.ofRows
private theorem box8145_11_gram56_run0_eq : (box8145_11_gram54_right.bind (run row8145Orientation.signs 16 0xb1855194b184b1649164816451626152b56121303210b1949164915421546152)) = box8145_11_gram56_run0 := by decide +kernel

private theorem box8145_11_gram56_run : box8145_11_gram54_right.bind (run row8145Orientation.signs 16 0xb1855194b184b1649164816451626152b56121303210b1949164915421546152) = box8145_11_gram56_run0 :=
  box8145_11_gram56_run0_eq

def box8145_11_gram56 : Tree 12 := .close 16 0xb1855194b184b1649164816451626152b56121303210b1949164915421546152
private theorem box8145_11_gram56_checked : box8145_11_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram56_run (by decide +kernel)

def box8145_11_gram54 : Tree 12 := .split 16 0x213032102130321021303210a1842130321085a6819686b996b8965486542154 1 5 (102297059168270) box8145_11_gram55 box8145_11_gram56
private theorem box8145_11_gram54_checked : box8145_11_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram53_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram54_run box8145_11_gram54_left_eq box8145_11_gram54_right_eq box8145_11_gram55_checked box8145_11_gram56_checked

private def box8145_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram53_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_11_gram57_run0 : Option (Grid 12) := box8145_11_gram57_run0Rows.map Grid.ofRows
private theorem box8145_11_gram57_run0_eq : (box8145_11_gram53_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_11_gram57_run0 := by decide +kernel

private theorem box8145_11_gram57_run : box8145_11_gram53_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_11_gram57_run0 :=
  box8145_11_gram57_run0_eq

def box8145_11_gram57 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_11_gram57_checked : box8145_11_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram57_run (by decide +kernel)

def box8145_11_gram53 : Tree 12 := .split 1 0xa265 4 5 (62210334500095) box8145_11_gram54 box8145_11_gram57
private theorem box8145_11_gram53_checked : box8145_11_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram52_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram53_run box8145_11_gram53_left_eq box8145_11_gram53_right_eq box8145_11_gram54_checked box8145_11_gram57_checked

private def box8145_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram52_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_11_gram58_run0 : Option (Grid 12) := box8145_11_gram58_run0Rows.map Grid.ofRows
private theorem box8145_11_gram58_run0_eq : (box8145_11_gram52_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_11_gram58_run0 := by decide +kernel

private theorem box8145_11_gram58_run : box8145_11_gram52_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_11_gram58_run0 :=
  box8145_11_gram58_run0_eq

def box8145_11_gram58 : Tree 12 := .close 1 0x9065
private theorem box8145_11_gram58_checked : box8145_11_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram52_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram58_run (by decide +kernel)

def box8145_11_gram52 : Tree 12 := .split 0 0x0 5 6 (149747776779571) box8145_11_gram53 box8145_11_gram58
private theorem box8145_11_gram52_checked : box8145_11_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram51_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram52_run box8145_11_gram52_left_eq box8145_11_gram52_right_eq box8145_11_gram53_checked box8145_11_gram58_checked

private theorem box8145_11_gram59_run : box8145_11_gram51_right.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram51_right :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram51_right

private def box8145_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram51_right 0 0 5 6 (149747776779571) false).map Grid.toRows)
private def box8145_11_gram59_left : Option (Grid 12) := box8145_11_gram59_leftRows.map Grid.ofRows
private theorem box8145_11_gram59_left_eq : splitChild? row8145Orientation.signs box8145_11_gram51_right 0 0 5 6 (149747776779571) false = box8145_11_gram59_left := by decide +kernel

private def box8145_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram51_right 0 0 5 6 (149747776779571) true).map Grid.toRows)
private def box8145_11_gram59_right : Option (Grid 12) := box8145_11_gram59_rightRows.map Grid.ofRows
private theorem box8145_11_gram59_right_eq : splitChild? row8145Orientation.signs box8145_11_gram51_right 0 0 5 6 (149747776779571) true = box8145_11_gram59_right := by decide +kernel

private theorem box8145_11_gram60_run : box8145_11_gram59_left.bind (run row8145Orientation.signs 0 0x0) = box8145_11_gram59_left :=
  run_from_zero row8145Orientation.signs 0 box8145_11_gram59_left

private def box8145_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram59_left 0 0 4 5 (62210334500095) false).map Grid.toRows)
private def box8145_11_gram60_left : Option (Grid 12) := box8145_11_gram60_leftRows.map Grid.ofRows
private theorem box8145_11_gram60_left_eq : splitChild? row8145Orientation.signs box8145_11_gram59_left 0 0 4 5 (62210334500095) false = box8145_11_gram60_left := by decide +kernel

private def box8145_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_11_gram59_left 0 0 4 5 (62210334500095) true).map Grid.toRows)
private def box8145_11_gram60_right : Option (Grid 12) := box8145_11_gram60_rightRows.map Grid.ofRows
private theorem box8145_11_gram60_right_eq : splitChild? row8145Orientation.signs box8145_11_gram59_left 0 0 4 5 (62210334500095) true = box8145_11_gram60_right := by decide +kernel

private def box8145_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram60_left.bind (run row8145Orientation.signs 15 0x541040525142504121405410405251425041214051424021214040525041))).map Grid.toRows)
private def box8145_11_gram61_run0 : Option (Grid 12) := box8145_11_gram61_run0Rows.map Grid.ofRows
private theorem box8145_11_gram61_run0_eq : (box8145_11_gram60_left.bind (run row8145Orientation.signs 15 0x541040525142504121405410405251425041214051424021214040525041)) = box8145_11_gram61_run0 := by decide +kernel

private theorem box8145_11_gram61_run : box8145_11_gram60_left.bind (run row8145Orientation.signs 15 0x541040525142504121405410405251425041214051424021214040525041) = box8145_11_gram61_run0 :=
  box8145_11_gram61_run0_eq

def box8145_11_gram61 : Tree 12 := .close 15 0x541040525142504121405410405251425041214051424021214040525041
private theorem box8145_11_gram61_checked : box8145_11_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram60_left = true :=
  Tree.checkToFrom_close_eq box8145_11_gram61_run (by decide +kernel)

private def box8145_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram60_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_11_gram62_run0 : Option (Grid 12) := box8145_11_gram62_run0Rows.map Grid.ofRows
private theorem box8145_11_gram62_run0_eq : (box8145_11_gram60_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_11_gram62_run0 := by decide +kernel

private theorem box8145_11_gram62_run : box8145_11_gram60_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_11_gram62_run0 :=
  box8145_11_gram62_run0_eq

def box8145_11_gram62 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_11_gram62_checked : box8145_11_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram60_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram62_run (by decide +kernel)

def box8145_11_gram60 : Tree 12 := .split 0 0x0 4 5 (62210334500095) box8145_11_gram61 box8145_11_gram62
private theorem box8145_11_gram60_checked : box8145_11_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram60_run box8145_11_gram60_left_eq box8145_11_gram60_right_eq box8145_11_gram61_checked box8145_11_gram62_checked

private def box8145_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram59_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_11_gram63_run0 : Option (Grid 12) := box8145_11_gram63_run0Rows.map Grid.ofRows
private theorem box8145_11_gram63_run0_eq : (box8145_11_gram59_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_11_gram63_run0 := by decide +kernel

private theorem box8145_11_gram63_run : box8145_11_gram59_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_11_gram63_run0 :=
  box8145_11_gram63_run0_eq

def box8145_11_gram63 : Tree 12 := .close 1 0x9065
private theorem box8145_11_gram63_checked : box8145_11_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram59_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram63_run (by decide +kernel)

def box8145_11_gram59 : Tree 12 := .split 0 0x0 5 6 (149747776779571) box8145_11_gram60 box8145_11_gram63
private theorem box8145_11_gram59_checked : box8145_11_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram59_run box8145_11_gram59_left_eq box8145_11_gram59_right_eq box8145_11_gram60_checked box8145_11_gram63_checked

def box8145_11_gram51 : Tree 12 := .split 5 0x96b8a4b8b46586545062 1 5 (137605077452749) box8145_11_gram52 box8145_11_gram59
private theorem box8145_11_gram51_checked : box8145_11_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram51_run box8145_11_gram51_left_eq box8145_11_gram51_right_eq box8145_11_gram52_checked box8145_11_gram59_checked

def box8145_11_gram19 : Tree 12 := .split 0 0x0 5 6 (108330507988080) box8145_11_gram20 box8145_11_gram51
private theorem box8145_11_gram19_checked : box8145_11_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram18_left = true :=
  Tree.checkToFrom_split_eq box8145_11_gram19_run box8145_11_gram19_left_eq box8145_11_gram19_right_eq box8145_11_gram20_checked box8145_11_gram51_checked

private def box8145_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram18_right.bind (run row8145Orientation.signs 32 0x82412130321082a9a9b892a8b8a5b59421848192a9825482984285429142b4a892a882a592859864a254a4529642854296b8a4b892b882a64295b4658654a2548254))).map Grid.toRows)
private def box8145_11_gram64_run0 : Option (Grid 12) := box8145_11_gram64_run0Rows.map Grid.ofRows
private theorem box8145_11_gram64_run0_eq : (box8145_11_gram18_right.bind (run row8145Orientation.signs 32 0x82412130321082a9a9b892a8b8a5b59421848192a9825482984285429142b4a892a882a592859864a254a4529642854296b8a4b892b882a64295b4658654a2548254)) = box8145_11_gram64_run0 := by decide +kernel

private def box8145_11_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_11_gram64_run0.bind (run row8145Orientation.signs 1 0x8241))).map Grid.toRows)
private def box8145_11_gram64_run32 : Option (Grid 12) := box8145_11_gram64_run32Rows.map Grid.ofRows
private theorem box8145_11_gram64_run32_eq : (box8145_11_gram64_run0.bind (run row8145Orientation.signs 1 0x8241)) = box8145_11_gram64_run32 := by decide +kernel

private theorem box8145_11_gram64_run : box8145_11_gram18_right.bind (run row8145Orientation.signs 33 0x82412130321082a9a9b892a8b8a5b59421848192a9825482984285429142b4a892a882a592859864a254a4529642854296b8a4b892b882a64295b4658654a2548254) = box8145_11_gram64_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x82412130321082a9a9b892a8b8a5b59421848192a9825482984285429142b4a892a882a592859864a254a4529642854296b8a4b892b882a64295b4658654a2548254 box8145_11_gram64_run0_eq (box8145_11_gram64_run32_eq)

def box8145_11_gram64 : Tree 12 := .close 33 0x82412130321082a9a9b892a8b8a5b59421848192a9825482984285429142b4a892a882a592859864a254a4529642854296b8a4b892b882a64295b4658654a2548254
private theorem box8145_11_gram64_checked : box8145_11_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box8145_11_gram64_run (by decide +kernel)

def box8145_11_gram18 : Tree 12 := .split 0 0x0 4 5 (110892962559343) box8145_11_gram19 box8145_11_gram64
theorem box8145_11_gram18_checked : box8145_11_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_11_gram18_run box8145_11_gram18_left_eq box8145_11_gram18_right_eq box8145_11_gram19_checked box8145_11_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
